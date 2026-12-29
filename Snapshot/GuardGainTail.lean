-- Lean 4.19 / 4.30-rc2. RiseGain + GuardTreeTest.
import RiseGain
import GuardTreeTest
namespace GuardGainTail
open RiseGain CrossScale Clock24 GuardSwitch StableEntry

-- Preserve the small source itself when its residue is admissible.
theorem unitLink {a q k r d : Nat} (e : a+1=2^(k+r)*q) (o : 0<r)
    (u : (2^k*q-1)%3≠0) (p : Match r d (3^k*q)) :
    ∃ y, 2^r*(y+1)=a+1 ∧ y<a ∧ y%3≠0 ∧
      run y (k+d)=run a (k+r+d) := by
  let y := 2^k*q-1
  have w : y+1=2^k*q := by unfold y;omega
  have h : 2^r*(y+1)=a+1 := by rw [w,e,Nat.pow_add];ac_rfl
  have g := Nat.mul_le_mul_right (y+1) (Nat.pow_le_pow_right (by decide : 0<2) o)
  rw [h] at g
  have f := RiseClock.climb w
  have t := RiseClock.climb e
  rw [Nat.pow_add,Nat.mul_comm (3^k),Nat.mul_assoc] at t
  refine ⟨y,h,by omega,u,?_⟩
  rw [shifted,shifted a,show run y k=3^k*q-1 by omega,
      show run a (k+r)=3^r*(3^k*q)-1 by omega]
  exact p

theorem link {v d e r s : Nat} (p : Match r d v) (q : Match s e (3^r*v)) :
    Match (s+r) (max d e) v := by
  have step {x y i : Nat} (h : run x i=run y i) (l : i≤max d e) :
      run x (max d e)=run y (max d e) := by
    rw [← Nat.add_sub_of_le l,shifted,shifted y,h]
  unfold Match at *
  rw [Nat.pow_add,Nat.mul_assoc]
  exact (step p (Nat.le_max_left _ _)).trans (step q (Nat.le_max_right _ _))

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

-- Kernel evaluates only one transition per certificate entry.
def walk (x c : Nat) : Nat → Nat × Nat
  | 0 => (x,c)
  | j+1 => walk (T x) (c+x%2) j

theorem spec (x c j : Nat) : walk x c j=(run x j,c+odds x j) := by
  induction j generalizing x c with
  | zero => simp [walk,run,odds]
  | succ j ih =>
    rw [walk,ih,Nat.add_comm j 1,shifted,ChargeLanding.splitOdds]
    simp [run,odds,Nat.add_assoc]

theorem certify (v d : Nat) (a : 0<v)
    (e : walk (3^2*v-1) 2 d=walk (v-1) 0 d) : RiseClock.Row 2 d v := by
  rw [spec,spec,Prod.mk.injEq] at e
  exact ⟨a,e.1,by omega⟩

theorem r22 : RiseClock.Row 2 22 (3^37%2^22) := certify _ _ (by decide) (by decide +kernel)
theorem r146 : RiseClock.Row 2 146 (3^35) := certify _ _ (by decide) (by decide +kernel)
theorem r153 : RiseClock.Row 2 153 (3^33) := certify _ _ (by decide) (by decide +kernel)

theorem cascade {V : Nat} (p : V%2^153=3^33) :
    Match 6 153 V := by
  have h (b d : Nat) (l : d≤153) :
      (3^b*V)%2^d=(3^b*3^33)%2^d := by
    conv => rhs;rw [← p]
    rw [Nat.mul_mod,Nat.mul_mod (3^b) (V%_),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)]
  have f : Match 2 153 V := (RiseClock.extend r153 p).symm
  have g : Match 2 146 (3^2*V) := (RiseClock.extend r146
    ((h 2 146 (by decide)).trans (by decide))).symm
  have k : Match 2 22 (3^(2+2)*V) := (RiseClock.extend r22
    ((h (2+2) 22 (by decide)).trans (by decide))).symm
  have result := link (link f g) k
  rw [show max (max 153 146) 22=153 by decide,show (2:Nat)+(2+2)=6 by decide] at result
  exact result
#print axioms cascade

end GuardGainTail
