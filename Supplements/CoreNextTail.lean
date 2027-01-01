import Proofs.CentralSupport
import Mathlib.Tactic
namespace CoreNextTail
open CoverProgress OddCharge Clock24 CrossScale WordCover Classical

noncomputable def tail (d b p q : ℕ) :=
  bill (fun i => bit (q*2^d<p*price d (b+i))) (2^d)

theorem priceShift (d x : ℕ) : price d (x+2^d)=price d x := by
  have e := DeepFork.shadow x 1 d
  simp only [Nat.mul_one] at e
  unfold price loss base top
  rw [e.1,e.2,Nat.mul_add,Nat.mul_add,Nat.mul_comm (2^d) (3^odds x d)]
  omega

theorem branch (d x : ℕ) :
    price (d+1) x = if run x d % 2 = 0 then price d x else 3*price d x + 2^d := by
  unfold price
  rw [exactLoss,odds]
  split
  · rename_i h; simp [h]
  · rw [show run x d%2=1 by omega,Nat.pow_succ]; omega

theorem pair (d x p q : ℕ) (l : p≤2*q) :
    bit (q*2^(d+1)<p*price (d+1) x) + bit (q*2^(d+1)<p*price (d+1) (x+2^d)) =
    bit ((2*q)*2^d<p*price d x) + bit ((2*q-p)*2^d<(3*p)*price d x) := by
  have z := DeepFork.shadow x 1 d
  simp only [Nat.mul_one] at z
  have a : 3^odds x d%2=1 := by
    generalize odds x d = j
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ];omega
  have h : (q*2^(d+1)<p*(3*price d x+2^d)) ↔ (2*q-p)*2^d < (3*p)*price d x := by
    have w := Nat.mul_le_mul_right (2^d) l
    rw [Nat.sub_mul,Nat.mul_add,show p*(3*price d x)=3*p*price d x by ring,
      show q*2^(d+1)=2*q*2^d by ring]
    omega
  rw [branch,branch,priceShift,z.2]
  by_cases e : run x d % 2=0
  · rw [if_pos e,if_neg (by omega),h,show q*2^(d+1)=2*q*2^d by ring]
  · rw [if_neg e,if_pos (by omega),h,show q*2^(d+1)=2*q*2^d by ring,Nat.add_comm]

theorem recur (d b p q : ℕ) (l : p≤2*q) :
    tail (d+1) b p q = tail d b p (2*q) + tail d b (3*p) (2*q-p) := by
  unfold tail
  rw [pow_succ' 2 d,SeedMass.parts,←TripleAverage.add]
  apply Competition.sumEq
  intro i _
  rw [← Nat.add_assoc b i,←pow_succ' 2 d]
  exact pair d _ _ _ l

theorem barrier (u v D p q : ℕ) (a : 0<p) (l : 2*p≤q)
    (x : u*(2*q+2*p) ≤ 4*p*D) (y : v*(2*q+5*p) ≤ 4*(3*p)*D) :
    (u+v)*(q+2*p) ≤ 4*p*(2*D) := by
  let X := 2*q+2*p
  let Y := 2*q+5*p
  have h : (q+2*p)*(Y+3*X) ≤ 2*X*Y := by
    unfold X Y
    nlinarith [Nat.mul_le_mul_left p l]
  apply (Nat.mul_le_mul_right_iff (show 0<X*Y by unfold X Y; positivity)).mp
  calc
    _ = (u*X*Y + v*Y*X)*(q+2*p) := by ring
    _ ≤ (4*p*D*Y + 4*(3*p)*D*X)*(q+2*p) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ x) (Nat.mul_le_mul_right _ y))
    _ = (q+2*p)*(Y+3*X)*(4*p*D) := by ring
    _ ≤ 2*X*Y*(4*p*D) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem trivialTail (d b p q : ℕ) : tail d b p q ≤ 2^d := by
  have f (n : ℕ) : bill (fun i => bit (q*2^d<p*price d (b+i))) n ≤ n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [bill];unfold bit at *;split <;> omega
  exact f _

theorem weakOne (d b p q : ℕ) (a : 0<p) :
    tail d b p q * (q+2*p) ≤ 4*p*2^d := by
  induction d generalizing p q with
  | zero =>
    by_cases l : 2*p≤q
    · simp [tail,bill,bit,price,loss,top,base,run,odds,show ¬ q<p by omega]
    · have t := trivialTail 0 b p q
      rw [pow_zero] at *
      nlinarith
  | succ d ih =>
    by_cases l : 2*p≤q
    · rw [recur _ _ _ _ (by omega),pow_succ' 2 d]
      apply barrier _ _ _ _ _ a l (ih _ _ a)
      simpa only [show 2*q-p+2*(3*p)=2*q+5*p by omega] using ih (3*p) (2*q-p) (by omega)
    · exact le_trans (Nat.mul_le_mul (trivialTail _ _ _ _) (show q+2*p≤4*p by omega))
        (le_of_eq (Nat.mul_comm ..))

end CoreNextTail

namespace CoreNextTail
open CoverProgress WordClasses WordCover

theorem exceptional (d b A : ℕ) :
    exceptions d b (A*2^d)*(A+2) ≤ 4*2^d := by
  simpa [tail,exceptions] using weakOne d b 1 A (by omega)

theorem normalized {d b M W : ℕ} (A : ℕ)
    (h : 3^d*M ≤ 3^d*exceptions d b (A*2^d) + W*(A*2^d)) :
    (A+2)*3^d*M ≤ (4*3^d + (A+2)*A*W)*2^d := by
  have z := Nat.mul_le_mul_left (3^d) (exceptional d b A)
  nlinarith [Nat.mul_le_mul_left (A+2) h]

theorem uniform (N d b A : ℕ) :
    (A+2)*3^d*MultiCover.tail N d b (2^d) ≤ (4*3^d + (A+2)*A*support N d b)*2^d :=
  normalized A (trimmed N d b _)

theorem lower {d M W c : ℕ} (p : 2^d≤c*M)
    (h : ∀ A : ℕ, (A+2)*3^d*M ≤ (4*3^d+(A+2)*A*W)*2^d) :
    3^d ≤ (2*c)*(8*c-2)*W := by
  have q : 0<c := by
    by_contra! j
    rw [show c=0 by omega,zero_mul] at p
    exact (Nat.two_pow_pos d).not_ge p
  have g := h (8*c-2)
  rw [show 8*c-2+2 = 8*c by omega] at g
  apply (Nat.mul_le_mul_right_iff (show 0<2^d by positivity)).mp
  nlinarith [Nat.mul_le_mul_left (8*3^d) p]

theorem supportLower {N d b c : ℕ} (p : 2^d≤c*MultiCover.tail N d b (2^d)) :
    3^d ≤ (2*c)*(8*c-2)*support N d b :=
  lower p (uniform N d b)

theorem keyLower {d b c : ℕ} (paid : Key → ℕ) (bin : ∀ k, paid k≤1)
    (p : 2^d≤c*CentralSupport.count d b paid) :
    3^d ≤ (2*c)*(8*c-2)*CentralSupport.weight d b paid :=
  lower p (fun A => normalized A (CentralSupport.trimmed d b _ paid bin))

theorem centerLower {d b c : ℕ} (p : 0<d) (h : 2^d≤c*FoldShell.sum FoldShell.live b (2^d)) :
    3^d ≤ (4*c)*(16*c-2)*CentralSupport.weight d b (CentralSupport.center c d) := by
  have r := keyLower _ (CentralSupport.centerBound c d) (CentralSupport.concentration c d b p h)
  rw [show 2*(2*c)=4*c by omega,show 8*(2*c)=16*c by omega] at r
  exact r

#print axioms priceShift
#print axioms branch
#print axioms pair
#print axioms recur
#print axioms barrier
#print axioms trivialTail
#print axioms weakOne
#print axioms exceptional
#print axioms normalized
#print axioms uniform
#print axioms lower
#print axioms supportLower
#print axioms keyLower
#print axioms centerLower
end CoreNextTail
