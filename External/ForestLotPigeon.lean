import ForestLotDigits
namespace ForestLotPigeon
open ForestGateFamily StripPoolPolicy Finset

theorem pool {n : ℕ} (a : 2^128≤n) (V : Finset ℕ)
    (h : StripPoolPolicy.count n*StripPoolPolicy.num n ≤ V.card+2^(987*height n/1000)+1)
    (Y : ℕ→ℕ) (b : ∀ i∈V,Y i≤(height n+1)^2*(2^(91*height n/100)+1)) :
    ∃ U⊆V,2^(78*height n/1000)<U.card ∧ ∃ y,∀ i∈U,Y i=y := by
  let F (y : ℕ) := V.filter fun i => Y i=y
  let T := range ((height n+1)^2*(2^(91*height n/100)+1)+1)
  obtain ⟨y,_,e⟩ := exists_max_image T (fun y => (F y).card)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨F y,filter_subset _ _,?_,y,fun _ i => (mem_filter.mp i).2⟩
  by_contra! q
  have big := (StripPoolRates.room a).1
  have size : 100000*(n+100)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have small : (height n+1)^2 ≤ 2^((n+1)*6*2) := by
    rw [pow_mul,pow_mul]
    apply Nat.pow_le_pow_left
    have g := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : n+1≤2^(n+1)) 6
    unfold height
    have : 0<(n+1)^6 := by positivity
    omega
  let m := 988*height n/1000+(n+1)*6*2+2
  have u : V.card≤2^m := by
    calc
      _ ≤ (T.biUnion F).card := card_le_card (fun i t => mem_biUnion.mpr
        ⟨Y i,mem_range.mpr (Nat.lt_succ_of_le (b i t)),mem_filter.mpr ⟨t,rfl⟩⟩)
      _ ≤ T.card*2^(78*height n/1000) := card_biUnion_le.trans
        ((sum_le_sum (fun i t => (e i t).trans q)).trans (by simp))
      _ ≤ 2^((n+1)*6*2+91*height n/100+2)*2^(78*height n/1000) := by
        apply Nat.mul_le_mul_right
        unfold T
        rw [card_range,pow_add,pow_add,show (2:ℕ)^2=4 by decide]
        have v := Nat.two_pow_pos (91*height n/100)
        have g := Nat.mul_le_mul small (show 2^(91*height n/100)+1≤2^(91*height n/100)*2 by omega)
        rw [←mul_assoc] at g
        have := Nat.mul_pos (Nat.two_pow_pos ((n+1)*6*2)) v
        omega
      _ ≤ _ := by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by unfold m;omega)
  have r : 2^(987*height n/1000) ≤ 2^m :=
    Nat.pow_le_pow_right (by decide) (by unfold m;omega)
  unfold StripPoolPolicy.count StripPoolPolicy.num at h
  rw [←pow_add] at h
  have k : 2^(m+2) ≤ 2^(52*height n/1000+937*height n/1000) :=
    Nat.pow_le_pow_right (by decide) (by unfold m;omega)
  rw [pow_add,show (2:ℕ)^2=4 by decide] at k
  have := Nat.two_pow_pos m
  omega

open Lean in
run_cmd do
  let n := `ForestLotPigeon.pool
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolRates.room,`Finset.card_biUnion_le,`Finset.exists_max_image] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestLotPigeon
