-- Lean 4.19 / 4.30.0-rc2. Direct competitors on every odd core.
import SummitPairTree
namespace SummitCore
open SummitRuns SummitResidue CrossScale Clock24 GuardSummit StableEntry FloorRoot
open PrimitiveRoots FloorUnion OddCharge WordCover Classical GuardSwitch

def startQ (Q h : Nat) := 2*(3^(h+1)*Q-1)
def codeQ (Q s m i : Nat) := startQ Q (Index s i)%2^(m+3+1)
def num (Q h : Nat) := 2^(h+2)*Q-1

theorem apartQ {s m i j Q : Nat} (ho : Q%2=1) (l : i<j) (w : j<2^m) :
    codeQ Q s m i ≠ codeQ Q s m j := by
  obtain ⟨r,b,u,o,e⟩ := valuation (by omega : 0<j-i) (show j-i<2^m by omega)
  let z := 3^(Index s i+1)*Q
  have q : z%2=1 := by
    have h (n : Nat) : 3^n%2=1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ];omega
    unfold z;rw [Nat.mul_mod,h,ho]
  have g : 3^(Index s j+1)*Q=z*(1+2^(r+3)*u) := by
    rw [show Index s j+1=Index s i+1+2*(j-i) by unfold Index;omega,Nat.pow_add,Nat.pow_mul]
    rw [Nat.mul_right_comm];change z*9^(j-i)=_
    rw [e]
  have f : startQ Q (Index s j)=startQ Q (Index s i)+2^(r+4)*(z*u) := by
    unfold startQ
    rw [g,Nat.mul_add, Nat.mul_one,Nat.mul_left_comm z,
      show (2:Nat)^(r+4)=2*2^(r+3) by rw [Nat.pow_succ'],Nat.mul_assoc 2 (2^(r+3)) (z*u)]
    change 2*(z+2^(r+3)*(z*u)-1)=2*(z-1)+2*(2^(r+3)*(z*u))
    have zp : 0<z := by omega
    omega
  have odd : z*u%2=1 := by rw [Nat.mul_mod,q,o]
  intro v
  unfold codeQ at v
  have dv := Nat.pow_dvd_pow 2 (show r+5≤m+3+1 by omega)
  have eq := congrArg (fun y => y%2^(r+5)) v
  dsimp only at eq
  rw [Nat.mod_mod_of_dvd _ dv,Nat.mod_mod_of_dvd _ dv,f] at eq
  let A := startQ Q (Index s i)
  let B := A+2^(r+4)*(z*u)
  have a := Nat.mod_add_div A (2^(r+5))
  have c := Nat.mod_add_div B (2^(r+5))
  have l : A%2^(r+5)=B%2^(r+5) := eq
  have e : 2^(r+4)*(2*(A/2^(r+5))+z*u)=2^(r+4)*(2*(B/2^(r+5))) := by
    have t : B=A+2^(r+4)*(z*u) := rfl
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc (2^_) 2,← Nat.pow_succ]
    change 2^(r+5)*(A/2^(r+5))+2^(r+4)*(z*u)=2^(r+5)*(B/2^(r+5))
    omega
  have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) e
  omega


def Witness (Q h d : Nat) := ∃ y, 4*(y+1)=3*(num Q h+1) ∧ y<num Q h ∧
    y%3≠0 ∧ run y (h+d)=run (num Q h) (h+2+d)

theorem meet {Q h d : Nat} (p : 0<Q) (e : run (startQ Q h) (d+1)=run (startQ Q h+1) (d+1)) :
    Witness Q h d := by
  have g : 0<2^(h+2)*Q := Nat.mul_pos (Nat.two_pow_pos _) p
  have z : num Q h+1=2^(h+2)*Q := by unfold num;omega
  have v : 0<3^(h+1)*Q := Nat.mul_pos (Nat.pow_pos (by decide)) p
  have a : run (startQ Q h) 1=3^(h+1)*Q-1 := by simp [startQ,run,T]
  have b : run (startQ Q h+1) 1=3^(1:Nat)*(3^(h+1)*Q)-1 := by
    change T (startQ Q h+1)=_
    unfold startQ T;split <;> omega
  rw [Nat.add_comm d 1,shifted,shifted (startQ Q h+1),a,b] at e
  exact RiseGain.direct (k:=h) (r:=1) z (by decide) e

theorem bound (s m N Q : Nat) (o : Q%2=1) (l : N≤2^m) :
    tally (fun i => ¬Witness Q (Index s i) (m+3)) N ≤
      tally (SummitResidue.Bad (m+4)) (2^(m+4)) := by
  rw [← Nat.one_mul (tally (SummitResidue.Bad _) _)]
  apply sumCover _ _ (fun j i => codeQ Q s m i=j)
  · intro i _ h
    have v : run (startQ Q (Index s i)) (m+3+1)≠run (startQ Q (Index s i)+1) (m+3+1) :=
      fun e => h (meet (by omega) e)
    exact ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _),project v,rfl⟩
  · intro j _ _
    apply cover _ (fun _ i => codeQ Q s m i=j)
    · exact fun _ _ e => ⟨0,by decide,e⟩
    · intro _ _ i u k v a b
      rcases Nat.lt_trichotomy i k with r|r|r
      · exact False.elim (apartQ o r (by omega : k<2^m) (a.trans b.symm))
      · exact r
      · exact False.elim (apartQ o r (by omega : i<2^m) (b.trans a.symm))

theorem checks (s m N Q : Nat) (o : Q%2=1) (l : N≤2^m) :
    tally (fun i => Check (num Q (Index s i)) (Index s i+2+(m+3))) N ≤
      tally (SummitResidue.Bad (m+4)) (2^(m+4)) := by
  apply Nat.le_trans _ (bound s m N Q o l)
  apply HubVariance.mono
  intro i _
  by_cases w : Witness Q (Index s i) (m+3)
  · have t : ¬Check (num Q (Index s i)) (Index s i+2+(m+3)) := by
      obtain ⟨y,_,a,u,e⟩ := w
      exact fun g => g y a u _ (by omega) _ (Nat.le_refl _) e
    simp [bit,t]
  · simp [bit,w];split <;> omega

theorem localGuard {a Q h d : Nat} (g : Guard a a)
    (p : ∃ i t, run (num Q h) i=run a t) (w : Witness Q h d) :
    4*(a+1)≤3*(num Q h+1) := by
  obtain ⟨i,t,e⟩ := p
  obtain ⟨y,b,_,u,f⟩ := w
  have r : run y (h+d+i)=run a (t+(h+2+d)) := by
    rw [shifted,f,← shifted,Nat.add_comm (h+2+d),shifted,e,← shifted]
  have := g _ y _ u r
  omega
#print axioms bound
#print axioms checks
#print axioms localGuard
end SummitCore
