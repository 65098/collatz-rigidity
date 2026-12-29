-- Lean 4.30.0-rc2. Uniform finite horizon, simultaneous widths and depths.
import GuardBloomCost
namespace GuardBloomWindow
open GuardBloomCost GuardSourceTower GuardSourceGrid GuardSourceBloom DepthPool Classical Filter
noncomputable section

def clip (H h : ℕ) := if h<H then pool h else ∅
def M := total pool
def rent (h : ℕ) : ℝ := 1/((h:ℝ)+1)^2
def reserve : ℝ := ∑' h, rent h
theorem rents : Summable rent := by
  unfold rent
  simpa [rent] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

theorem sub (H h : ℕ) : clip H h⊆pool h := by unfold clip;split <;> simp
theorem mono : Monotone M := by
  intro i j l
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
    (fun _ _ _ => by unfold mass;positivity)

theorem wide {S T : ℕ → Finset ℕ} (fit : Fits S) (a : ∀ h, S h⊆T h) {w W d : ℕ} (l : w≤W) (h : ℕ) :
    rows S W d h⊆rows T w d h := by
  induction d generalizing h with
  | zero => exact a h
  | succ d ih =>
    intro x b
    obtain ⟨v,g⟩ := Finset.mem_filter.mp b
    apply Finset.mem_filter.mpr
    refine ⟨ih h v,?_⟩
    intro r p
    obtain ⟨j,z,y,u,e⟩ := g r (p.trans_le (Nat.pow_le_pow_right (by decide) l))
    refine ⟨j,by omega,y,ih j u,?_⟩
    have q := Nat.pow_dvd_pow 2 (show h+1+w≤h+1+W by omega)
    rw [← Nat.mod_mod_of_dvd y q,e]
    -- The parent is a genuine (h+1)-bit word.
    have k := Finset.mem_range.mp (fit h (GuardSourceGrid.sub _ _ _ _ v))
    have m := Nat.mul_le_mul_left (2^(h+1)) p
    rw [Nat.mul_succ,← pow_add] at m
    exact Nat.mod_eq_of_lt (by omega)

theorem shorter {S : ℕ → Finset ℕ} (w h : ℕ) {d D : ℕ} (l : d≤D) :
    rows S w D h⊆rows S w d h := by
  induction l with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact (Finset.filter_subset _ _).trans ih

theorem select {N H w d : ℕ} (l : M N+reserve+cost w d<M H) :
    ∃ h, N≤h ∧ h<H ∧ 2^h<(h+1)^2*(rows (clip H) w d h).card := by
  by_contra! b
  let S := rows (clip H) w d
  have s : M H≤total S H+cost w d := by
    have e : M H=total (clip H) H := by
      unfold M total
      apply Finset.sum_congr rfl
      intro h p
      simp [mass,clip,Finset.mem_range.mp p]
    rw [e]
    exact trim (fun h => (sub H h).trans (fitsPool h)) w d H
  have t : total S H≤M N+reserve := by
    let g := fun h => if h<N then mass pool h else 0
    have f (h) (p : h∈Finset.range H) : mass S h ≤ g h + rent h := by
      by_cases q : h<N
      · apply le_add_of_le_of_nonneg _ (by unfold rent;positivity)
        unfold g;rw [if_pos q];unfold mass
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
          ((GuardSourceGrid.sub _ _ _ _).trans (sub H h)))) (by positivity)
      unfold g;rw [if_neg q,zero_add]
      unfold mass rent S
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast (b h (by omega) (Finset.mem_range.mp p)).trans
        (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ h))
    apply (Finset.sum_le_sum f).trans
    rw [Finset.sum_add_distrib]
    apply add_le_add _ (rents.sum_le_tsum _ (fun _ _ => by unfold rent;positivity))
    unfold g
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun h m => Finset.mem_range.mpr (Finset.mem_filter.mp m).2)
      (fun _ _ _ => by unfold mass;positivity)
  exact l.not_ge (s.trans (add_le_add_left t _))
end
end GuardBloomWindow
