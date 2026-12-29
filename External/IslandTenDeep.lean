-- Lean 4.30.0-rc2. Depends on External/IslandClean.
import IslandClean
import IslandTenCount
namespace IslandTenDeep
open IslandWindow IslandTenBase IslandRules IslandTenLift GateTest PrimitiveRoots Classical

def P (y : ℕ) := Clean y ∧ Apart y

theorem bound (h : ℕ) : block Clean (h+9+2) 1 ≤ 129*block P (h+9) 11 := by
  have a := IslandTenCount.transport (2^(h+9))
  unfold block
  rw [pow_succ 2 (h+9+2), pow_add 2 (h+9) 2,pow_add 2 (h+9) 11,
    show 2^(h+9)*2^2*2=8*2^(h+9) by omega,
    show 2^(h+9)*2^2=4*2^(h+9) by omega,
    show 2^(h+9)*2^11=2048*2^(h+9) by omega]
  apply a.trans
  apply Nat.mul_le_mul_left
  rw [← Nat.one_mul (tally (fun t => _ ∧ P t) _)]
  apply sumCover _ _ (fun y x => x=y)
  · rintro x l ⟨u,p⟩
    have w : 512≤2^(h+9) := Nat.pow_le_pow_right (by decide : 0<2) (show 9≤h+9 by omega)
    exact ⟨x,l,⟨u,sound p (w.trans u)⟩,rfl⟩
  intro y _ _
  apply FloorUnion.cover _ (fun _ x => x=y)
  · exact fun _ _ e => ⟨0,by decide,e⟩
  exact fun _ _ _ _ _ _ a b => a.trans b.symm

theorem deep (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ¬Summable (fun h : ℕ => (block P h 1 : ℝ)/2^h) := by
  intro s
  apply IslandClean.deep bad
  apply (summable_nat_add_iff 11).mp
  apply Summable.of_nonneg_of_le (fun h => by positivity) _
    (((summable_nat_add_iff 9).mpr (widen P s 11)).mul_left (129:ℝ))
  intro h
  rw [← mul_div_assoc]
  apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact_mod_cast bound h
#print axioms deep
end IslandTenDeep
