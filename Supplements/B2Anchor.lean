import GuardLinkPoolPhase
namespace B2Anchor
open GuardLinkPoolPhase
open ForestPoolPairs GuardLinkFan GuardDualTable GuardDualSlope GuardDualStrip
open IslandPortRatioPoolMatch IslandPortRatioPoolWord IslandPortRatioPalette
open IslandPortRatioRelay StripTriStamp Finset Classical
noncomputable section
variable {n : ℕ} {P Q : Pair n} {E V : Finset ℕ}
theorem minimum_anchor (p : real P) (j) (b) {i : ℕ → ℕ} (u : E.Nonempty) (g : ∀ y∈E, i y∈rows P) :
    ∃ o∈E, (∀ y∈E, rem0 P j b (i o) ≤ rem0 P j b (i y)) ∧ ∀ y∈E, disp P j b (i y) (i o)/(m P j b:ℤ)=
      (value P j b (i y):ℤ)-value P j b (i o) := by
  obtain ⟨o,v,t⟩ := exists_min_image E (fun y => rem0 P j b (i y)) u
  refine ⟨o,v,t,?_⟩
  intro y r
  have h := t y r
  have c : rem0 P j b (i y)<m P j b := Nat.mod_lt _ (pos P j b)
  rw [identity p (g y r) (g o v),add_comm,Int.add_mul_ediv_left _ _ (by exact_mod_cast (pos P j b).ne'),
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
#print axioms minimum_anchor
end
end B2Anchor
