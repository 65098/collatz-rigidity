import SixReturn
import SlowCylinder
import TripleWitness
import ResidualTriple
namespace ResidualBudget
open CrossScale Clock24 LandingLift CutCollision SixReturn OddCharge HubVariance

-- One candidate per block remains mandatory even if deletion is arbitrary.
theorem lowerBlock (j A C : Nat) (h : Cell j A C) (f : Nat → Nat)
    (accept : ∀ a, Rescue j (A+128^j*a) → 1≤f a) (n : Nat) :
    n ≤ bill (fun a => f (128+a)) (128*n) := by
  obtain ⟨r,hr,p,_⟩ := conditional _ _ _ h
  let g := fun a => f (128+a)
  have monoB (a b : Nat) (e : a≤b) : bill g a≤bill g b := by
    induction b with
    | zero => rw [show a=0 by omega];omega
    | succ b ih =>
      by_cases w : a≤b
      · rw [bill];exact Nat.le_trans (ih w) (Nat.le_add_right _ _)
      rw [show a=b+1 by omega];omega
  change n≤bill g (128*n)
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have y := Nat.le_trans ih (monoB (128*n) (128*n+r) (by omega))
    have w : 1≤g (128*n+r) := by
      unfold g
      apply accept
      rw [show 128+(128*n+r)=r+128*(n+1) by omega]
      exact p (n+1) (by omega)
    apply Nat.le_trans _ (monoB (128*n+r+1) (128*(n+1)) (by omega))
    rw [bill]
    omega

theorem contraction (mass blocks : Nat → Nat) (K : Nat)
    (fraction : ∀ i, mass i ≤ K*(128*blocks i))
    (earn : ∀ i, mass (i+1)+blocks i ≤ mass i) (t : Nat) :
    (K*128)^t * mass t ≤ (K*128-1)^t * mass 0 := by
  apply ResidualTriple.decay
  · intro i
    have h := fraction i
    rw [← Nat.mul_assoc] at h
    have g := earn i
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (by omega))
  intro i
  have := earn i
  omega

-- Positive mass that survives every test at cut 5 and above bounds the number
-- of rounds of uniform conditional contraction.
theorem floorBound (mass : Nat → Nat) (f D t : Nat)
    (keep : ∀ i≤t, f≤mass i) (drop : ∀ i<t, mass (i+1)≤mass i ∧
      mass i≤D*(mass i-mass (i+1))) : t*f + D*mass t ≤ D*mass 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have p := ih (fun i hi => keep i (by omega)) (fun i hi => drop i (by omega))
    obtain ⟨a,b⟩ := drop t (by omega)
    rw [Nat.mul_sub] at b
    have h := Nat.mul_le_mul_left D a
    have g := keep t (by omega)
    rw [Nat.succ_mul t f];omega

theorem masked (n : Nat) (x y : Nat → Nat) (w : Nat → Nat)
    (shield : ∀ i<n, w i≤1 ∧ (w i=1 → Fresh 4 (x i) (y i)))
    (left : Nat → Nat → Nat)
    (cert : ∀ t, ∀ i<n, left t i=0 → ∃ B≥5, Same B (x i) (y i)) (t : Nat) :
    bill w n ≤ bill (left t) n := by
  apply mono
  intro i hi
  obtain ⟨a,b⟩ := shield i hi
  by_cases h : w i≤left t i
  · exact h
  obtain ⟨B,p,g⟩ := cert t i hi (by omega)
  exact False.elim ((b (by omega)).2 B p g)

theorem eleven :
    ∀ a ∈ TripleWitness.samples, ∀ k,
      let x := lift k (X 648 a)
      let y := lift k (Y 648 a 27 43)
      let z := SiblingHub.S (lift k (W 648 a 89))
      Fresh 4 x z ∧ Fresh 4 y z := by
  intro a ha k
  have h := (TripleWitness.examples.2.2 a ha).2 k
  exact anchor _ _ _ _ h.2.2.2.2.1

#print axioms lowerBlock
#print axioms contraction
#print axioms floorBound
#print axioms masked
#print axioms eleven
end ResidualBudget
