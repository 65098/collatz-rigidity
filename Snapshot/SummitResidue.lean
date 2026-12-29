-- Lean 4.19 / 4.30-rc2. No uniformity assumption on a finite interval.
import SummitRunCount
namespace SummitResidue
open SummitRuns SummitRunCount CrossScale Clock24 GuardSummit
open PrimitiveRoots FloorUnion OddCharge WordCover Classical

theorem valuation {m t : Nat} (p : 0<t) (h : t<2^m) :
    ∃ r<m, ∃ u, u%2=1 ∧ 9^t=1+2^(r+3)*u := by
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    by_cases b : t%2=1
    · have a (i : Nat) : 9^(2*i)%16=1 := by
        induction i with
        | zero => decide
        | succ i w => rw [Nat.mul_succ,Nat.pow_add];omega
      have v := a (t/2)
      have w : 9^t%16=9 := by rw [show t=2*(t/2)+1 by omega,Nat.pow_succ];omega
      have y := Nat.mod_add_div (9^t) 16
      exact ⟨0,by omega,1+2*(9^t/16),by omega,by omega⟩
    · rw [Nat.pow_succ] at h
      obtain ⟨r,l,u,g,w⟩ := ih (t:=t/2) (by omega) (by omega)
      let z := 9^(t/2)
      have q : z%4=1 := by unfold z;rw [w,Nat.pow_add, Nat.mul_right_comm];omega
      have v : z+1=2*((z+1)/2) := by omega
      have o : u*((z+1)/2)%2=1 := by rw [Nat.mul_mod,g,show (z+1)/2%2=1 by omega]
      refine ⟨r+1,by omega,_,o,?_⟩
      have a : 9^t=z*z := by rw [show t=2*(t/2) by omega,Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two]
      have e : z*z=1+(2^(r+3)*u)*(z+1) := by
        rw [Nat.mul_add,Nat.mul_one]
        have y : z*z=z+2^(r+3)*u*z := by
          conv => lhs;lhs;unfold z;rw [w]
          rw [Nat.add_mul,Nat.one_mul]
        change z=1+2^(r+3)*u at w
        omega
      rw [a,e,show r+1+3=r+3+1 by omega,Nat.pow_succ 2 (r+3)]
      conv => lhs;rw [v]
      ac_rfl

def point (s d i : Nat) := start (Index s i)%2^(d+1)

theorem apart {s m i j : Nat} (l : i<j) (w : j<2^m) :
    point s (m+3) i ≠ point s (m+3) j := by
  obtain ⟨r,b,u,o,e⟩ := valuation (by omega : 0<j-i) (show j-i<2^m by omega)
  let z := 3^(Index s i+1)
  have q : z%2=1 := by
    have h (n : Nat) : 3^n%2=1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ];omega
    exact h _
  have g : 3^(Index s j+1)=z*(1+2^(r+3)*u) := by
    rw [show Index s j+1=Index s i+1+2*(j-i) by unfold Index;omega,Nat.pow_add,Nat.pow_mul]
    change z*9^(j-i)=_
    rw [e]
  have f : start (Index s j)=start (Index s i)+2^(r+4)*(z*u) := by
    unfold start
    rw [g,Nat.mul_add, Nat.mul_one,Nat.mul_left_comm z,
      show (2:Nat)^(r+4)=2*2^(r+3) by rw [Nat.pow_succ'],Nat.mul_assoc]
    change 2*(z+2^(r+3)*(z*u)-1)=2*(z-1)+2*(2^(r+3)*(z*u))
    have zp : 0<z := Nat.pow_pos (by decide)
    omega
  have odd : z*u%2=1 := by rw [Nat.mul_mod,q,o]
  intro v
  unfold point at v
  have dv := Nat.pow_dvd_pow 2 (show r+5≤m+3+1 by omega)
  have eq := congrArg (fun y => y%2^(r+5)) v
  dsimp only at eq
  rw [Nat.mod_mod_of_dvd _ dv,Nat.mod_mod_of_dvd _ dv,f] at eq
  let A := start (Index s i)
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

def Bad (n x : Nat) := ¬(run x n=run (x+1) n ∧ odds x n=odds (x+1) n)

theorem project {x n : Nat} (e : run x n≠run (x+1) n) : Bad n (x%2^n) := by
  rintro ⟨h,o⟩
  apply e
  have p := (DeepFork.shadow (x%2^n) (x/2^n) n).2
  have q := (DeepFork.shadow (x%2^n+1) (x/2^n) n).2
  rw [Nat.mod_add_div,h,o] at p
  rw [Nat.add_right_comm,Nat.mod_add_div] at q
  exact p.trans q.symm

theorem cost (s m N : Nat) (l : N≤2^m) :
    tally (Miss s (m+3)) N ≤ 1+tally (Bad (m+3+1)) (2^(m+3+1)) := by
  let R := fun j i => 0<i ∧ point s (m+3) (i-1)=j
  have h : tally (fun i => Miss s (m+3) i ∧ 0<i) N ≤
      1*tally (Bad (m+3+1)) (2^(m+3+1)) := by
    apply sumCover _ _ R
    · rintro i b ⟨p,g⟩
      exact ⟨_,Nat.mod_lt _ (Nat.pow_pos (by decide : 0<2)),project
        (p.resolve_left (by omega)),g,rfl⟩
    · intro j _ _
      apply cover _ (fun _ i => R j i)
      · exact fun _ _ p => ⟨0,by decide,p⟩
      · rintro _ _ i y k z ⟨p,a⟩ ⟨q,b⟩
        rcases Nat.lt_trichotomy (i-1) (k-1) with v|v|v
        · exact False.elim (apart v (by omega : k-1<2^m) (a.trans b.symm))
        · omega
        · exact False.elim (apart v (by omega : i-1<2^m) (b.trans a.symm))
  have g : tally (fun i => i=0) N≤1 := by
    apply cover _ (fun _ i => i=0)
    · exact fun _ _ p => ⟨0,by decide,p⟩
    · exact fun _ _ _ _ _ _ a b => a.trans b.symm
  rw [Nat.one_mul] at h
  apply Nat.le_trans _ (Nat.add_le_add g h)
  unfold tally;rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i _
  by_cases u : i=0
  · simp [bit,u];split <;> omega
  · simp [bit,u,Nat.pos_of_ne_zero u]

theorem total (s m N : Nat) (l : N≤2^m) (hi : 2*(m+3)≤s) (o : s%2=1)
    (A : Nat → Nat) (g : ∀ i<N, Family (A i) (Index s i)) :
    tally (Keep s (m+3) N A) N ≤ 2*(1+tally (Bad (m+3+1)) (2^(m+3+1))) :=
  Nat.le_trans (bound s (m+3) N hi o (by omega) A g) (Nat.mul_le_mul_left _ (cost s m N l))
#print axioms valuation
#print axioms apart
#print axioms total
end SummitResidue
