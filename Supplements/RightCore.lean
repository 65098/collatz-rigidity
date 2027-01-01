import StripFanCore
namespace RightCore
open StripMeetFan StripFanCore CrossScale Clock24 Classical
theorem eventuallyStable (S : Pool) (j : ℕ) :
    ∃ n, ∀ m≥n, step S m j = core S j := by
  obtain ⟨n,e⟩ := stable S j
  refine ⟨n,fun m h => Finset.Subset.antisymm ?_ ?_⟩
  · rw [←e]; exact down S h j
  · exact fun _ w => (Finset.mem_filter.mp w).2 m
theorem congruent {S : Pool} {B W r z x : ℕ} {p : Key}
    (a : x∈fan S B W r z p) :
    OddCharge.loss x p.1 ≡ 2^p.1*run z p.2.1 [MOD 3^p.2.2] := by
  obtain ⟨_,m,u⟩ := Finset.mem_filter.mp a
  rw [← m,← u]
  have e : 2^p.1*run x p.1=OddCharge.loss x p.1+3^odds x p.1*x :=
    (Nat.sub_add_cancel (OddCharge.ordered x p.1)).symm
  unfold Nat.ModEq
  rw [e,Nat.add_mul_mod_self_left]
#print axioms eventuallyStable
#print axioms congruent
end RightCore
