import GuardFastVisits

namespace ForestReverse
open GuardFastVisits GuardWalkVolume GuardWalkWeight ForestReturn IslandPortReturn
open StripStopping GuardSourceTower Classical

theorem term (D : ActiveWalk.Budget) {S : ℕ → Finset ℕ} (sub : ∀ j, S j⊆DepthPool.pool j)
    {i x : ℕ} (reg : StripWidths.Regular i x) (K T n : ℕ) :
    share S K T i x n / (1+(StripWidths.gap i x:ℝ)+(n+1:ℕ).sqrt) * fee i x ≤
      4 * (((fiber S i x (i+(n+1))).card:ℝ)/2^(n+1)) := by
  have p := Finset.mem_range.mp (GuardBloomCost.fitsPool i reg.1)
  obtain ⟨s,_,e,_,pos⟩ := StripWidths.state reg
  have gap : (1:ℝ) ≤ StripWidths.gap i x := by exact_mod_cast (show 1≤StripWidths.gap i x by omega)
  have b : mass (repeated S K T i x) n = StripLaw.portion i x (n+1)*share S K T i x n := by
    unfold share survivors mass
    rw [Nat.add_sub_cancel_left]
    unfold StripLaw.portion
    have g := count S sub K T i x n
    unfold survivors at g
    rw [Nat.add_sub_cancel_left] at g
    by_cases z : (StripHoles.live i (n+1) (i+1+(n+1)) x).card=0
    · simp [z,Nat.eq_zero_of_le_zero (g.trans z.le)]
    field_simp
  have y : fee i x / (1+(StripWidths.gap i x:ℝ)+(n+1:ℕ).sqrt) ≤ 4*StripLaw.portion i x (n+1) := by
    have u := (sandwich D p reg.2 (n+1)).1
    have a : fee i x / (1+(StripWidths.gap i x:ℝ)+(n+1:ℕ).sqrt) ≤
        2 * curve (AdjacentSmall.gap x (i+1)) (n+1) := by
      unfold fee curve
      unfold StripWidths.gap at *
      rw [add_comm (1:ℝ) _,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith only [u,a]
  have z : (repeated S K T i x n).card ≤ (fiber S i x (i+(n+1))).card := by
    apply (Finset.card_le_card (show repeated S K T i x n⊆words S K i x n from
      Finset.filter_subset _ _)).trans
    rw [GuardFastVisits.size S]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have l := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr z) (by positivity : (0:ℝ)≤2^(n+1))) (by norm_num : (0:ℝ)≤4)
  apply le_trans _ l
  unfold mass at b
  rw [b]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right y
    (show 0≤share S K T i x n by unfold share;positivity)) |>.trans_eq (by ring)

theorem bound (D : ActiveWalk.Budget) {S : ℕ → Finset ℕ} (sub : ∀ j, S j⊆DepthPool.pool j)
    {i x : ℕ} (p : StripWidths.Regular i x) (A H : ℕ) :
    scoreAt S A i x H * fee i x ≤ 4 * volume S i x H := by
  let f := fun n : ℕ => i+(n+1)
  let R := Finset.range (H-i-1)
  have inj : Set.InjOn f (R : Set ℕ) := by intro a _ b _ e;unfold f at e;omega
  have inc : R.image f ⊆ (Finset.range H).filter (fun j => i≤j) := by
    intro y hy
    obtain ⟨n,q,rfl⟩ := Finset.mem_image.mp hy
    have := Finset.mem_range.mp q
    unfold f
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩
  let G := fun j => ((fiber S i x j).card:ℝ)/2^(j-i)
  have u := Finset.sum_le_sum_of_subset_of_nonneg (f:=G) inc (fun j _ _ => by unfold G;positivity)
  rw [Finset.sum_image inj] at u
  apply le_trans _ (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ)≤4))
  unfold scoreAt GuardFastVisits.sum
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  unfold G f
  rw [Nat.add_sub_cancel_left]
  exact term D sub p _ _ n

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReverse.term, #[`GuardWalkVolume.sandwich, `GuardFastVisits.size, `StripWidths.state]),
      (`ForestReverse.bound, #[`ForestReverse.term])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReverse
