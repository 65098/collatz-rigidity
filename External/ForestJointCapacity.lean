import IslandPortRatioFineJoint
namespace ForestJointCapacity
open ForestGateFamily ForestJointSafe StripPoolSample StripPoolBlind GuardDualSlope
open IslandPortRatioPoolWord IslandPortRatioFineJoint IslandPortRatioFinePack
open StripPreSpan StripFuzzySpan Finset Classical
noncomputable section
variable {n k d : ℕ} {f : ℕ → Sample n} {E Z T : Finset ℕ}

theorem capacity (h : Joint f E Z T d) (c : Complex f E T k) (a : E.Nonempty) :
    T.card ≤ 2^(height n-k)/tol n+1 := by
  obtain ⟨i,b⟩ := a
  obtain ⟨r,u,_⟩ := h
  let v := fun x => out (atRow (F f i) (r x i)) 0 false
  have dist (x) (hx : x∈T) (y) (hy : y∈T) (p : x≠y) :
      ¬Around (v x) (v y) (tol n-1) ∧ v x≤v y+2^(height n-k) := by
    have g := (u x hx).1.1 i b
    have l := (u y hy).1.1 i b
    have z := c x hx y hy p i b i b _ g.1 _ l.1 g.2.1 l.2.1 0 false
    exact ⟨(z.1 0 false).1,z.2⟩
  by_cases e : T.Nonempty
  · obtain ⟨y,hy,minimal⟩ := exists_min_image T v e
    let bin := fun x => (v x-v y)/tol n
    have pos : 0<tol n := Nat.two_pow_pos _
    have inj : Set.InjOn bin T := by
      intro x hx z hz eq
      by_contra ne
      apply (dist x hx z hz ne).1
      have left := Nat.mod_add_div (v x-v y) (tol n)
      have right := Nat.mod_add_div (v z-v y) (tol n)
      change (v x-v y)/tol n=(v z-v y)/tol n at eq
      rw [eq] at left
      have := Nat.mod_lt (v x-v y) pos
      have := Nat.mod_lt (v z-v y) pos
      have := minimal x hx
      have := minimal z hz
      unfold Around;omega
    have sub : T.image bin ⊆ range (2^(height n-k)/tol n+1) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.div_le_div_right
      by_cases m : x=y
      · simp [m]
      have := (dist x hx y hy m).2
      exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; assumption)
    simpa only [card_image_of_injOn inj,card_range] using card_le_card sub
  simp [not_nonempty_iff_eq_empty.mp e]

theorem slack {R m : ℕ} (a : (d+2)*(m+1)+R+k<budget n m) :
    2^(R+3*height n/100) ≤ 2^(height n-k)/tol n := by
  rw [Nat.le_div_iff_mul_le (show 0<tol n from Nat.two_pow_pos _),tol,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold budget large g at *
  omega
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestJointCapacity.capacity, #[`ForestJointSafe.Joint, `IslandPortRatioFineJoint.Complex,
        `Finset.exists_min_image, `Finset.card_image_of_injOn]),
      (`ForestJointCapacity.slack, #[`IslandPortRatioFinePack.budget,
        `StripPreSpan.tol, `Nat.pow_le_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestJointCapacity
