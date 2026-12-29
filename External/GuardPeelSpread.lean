-- Lean 4.30.0-rc2. Count distinct states on many separated descendant levels.
import GuardPeelFiber
namespace GuardPeelSpread
open GuardMissEnergy GuardMissPair GuardMissPeel GuardPeelFiber StripStopping IslandPortReturn
open GuardBloomCost Finset Classical CrossScale
noncomputable section
def cash (d : ℕ) := (192-(d%96:ℕ):ℝ)/2^(d/96)
theorem pay (d : ℕ) : 1/(2:ℝ)^(d/96)=cash d-cash (d+1) := by
  unfold cash
  by_cases h : d%96=95
  · rw [h,show (d+1)%96=0 by omega,show (d+1)/96=d/96+1 by omega,pow_succ]
    push_cast;ring
  rw [show (d+1)%96=d%96+1 by omega,show (d+1)/96=d/96 by omega]
  push_cast;ring
theorem reserve (H i : ℕ) :
    ∑ j∈(range H).filter (i<·), 1/(2:ℝ)^((j-i)/96) ≤ 192 := by
  let U := (range H).filter (i<·)
  let f := fun j => j-i
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro a l b m e
    have := (mem_filter.mp l).2
    have := (mem_filter.mp m).2
    unfold f at e;omega
  have s : U.image f ⊆ range H := by
    intro d t
    obtain ⟨j,m,rfl⟩ := mem_image.mp t
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp m).1))
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun d => 1/(2:ℝ)^(d/96)) s
    (fun _ _ _ => by positivity)
  rw [sum_image inj] at a
  apply a.trans
  simp_rw [pay]
  rw [sum_range_sub']
  have q : (↑(H%96):ℝ) < 96 := by exact_mod_cast Nat.mod_lt H (by decide : 0<96)
  have p : 0≤cash H := div_nonneg (by linarith) (by positivity)
  have e : cash 0=192 := by norm_num [cash]
  linarith

variable (P : Family) (V : ℕ → ℕ → Finset ℕ) (i x : ℕ)
def kids (j : ℕ) := (fiber P i x j).filter (keep P V i j)
def states (j : ℕ) := (kids P V i x j).image (fun y => run y (j+1+(j-i)))
def rich (j : ℕ) := 2^((j-i)/96) ≤ (states P V i x j).card
def levels (H : ℕ) := ((range H).filter (i<·)).filter (rich P V i x)
def clean (P : Family) := ∀ j, ∀ y∈P j, y∈DepthPool.pool j ∧ y∉exception j
theorem thin (a : clean P) {j : ℕ} (l : i<j) (t : ¬rich P V i x j) :
    ((kids P V i x j).card:ℝ)/2^(j-i) ≤ 1/2^((j-i)/96) := by
  by_cases h : (kids P V i x j).Nonempty
  · obtain ⟨y,m⟩ := h
    have g := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp m).2).1).2.1
    have b := spread (x:=x) (T:=kids P V i x j) l g (by
      intro z v
      obtain ⟨p,q⟩ := mem_filter.mp (mem_filter.mp v).1
      exact mem_filter.mpr ⟨(a j z p).1,q⟩)
      (fun z v => (a j z (mem_filter.mp (mem_filter.mp v).1).1).2)
    let r := 2^((j-i)/96)
    have u : r*r ≤ 2^((j-i)/48) := by
      unfold r;rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
    have e : (states P V i x j).card≤r := (lt_of_not_ge t).le
    have d := (Nat.mul_le_mul_right _ u).trans (b.trans (Nat.mul_le_mul_right _ e))
    rw [mul_assoc] at d
    have c := Nat.le_of_mul_le_mul_left d (show 0<r from Nat.two_pow_pos _)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast c
  simp [not_nonempty_iff_eq_empty.mp h]

theorem cap (a : clean P) (H : ℕ) :
    outgoing P H V i x * fee i x ≤ ((levels P V i x H).card:ℝ)+192 := by
  unfold outgoing
  rw [div_mul_cancel₀ _ (by unfold fee;positivity),← sum_filter_add_sum_filter_not _ (rich P V i x)]
  apply add_le_add
  · apply (sum_le_card_nsmul _ _ (1:ℝ) (fun j m => ?_)).trans
    · rw [nsmul_eq_mul,mul_one];exact le_rfl
    rw [div_le_iff₀ (by positivity),one_mul]
    norm_cast
    apply le_trans (card_le_card (filter_subset _ _))
    exact IslandPortRelative.trivialBound (fun j y v => fitsPool _ (a j y v).1)
      (mem_filter.mp (mem_filter.mp m).1).2.le x
  apply le_trans _ (reserve H i)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun j => ¬rich P V i x j) _) (fun _ _ _ => by positivity))
  exact sum_le_sum fun j m => thin P V i x a (mem_filter.mp (mem_filter.mp m).1).2 (mem_filter.mp m).2

theorem children {H V R n} (a : clean P) (p : x∈stage P H V R (n+1) i)
    {W : ℕ} (w : 0<W) :
    ∃ T ⊆ levels (stage P H V R n) (V n) i x H, (∀ j∈T,i+W≤j) ∧
      (∀ j∈T,∀ k∈T,j<k → j+W≤k) ∧
      R n * fee i x < W*((T.card:ℝ)+1)+192 := by
  let U := stage P H V R n
  obtain ⟨T,s,b,l,g⟩ := IslandPortVisitPack.pack (V:=levels U (V n) i x H) (h:=i) w
    (fun j m => (mem_filter.mp (mem_filter.mp m).1).2.le)
  refine ⟨T,s,l,g,?_⟩
  have d := (mul_lt_mul_of_pos_right (inside P H V R p).2.2 (show 0<fee i x by unfold fee;positivity)).trans_le
    (cap U (V n) i x (fun j y m => a j y (sub P H V R n j m)) H)
  exact d.trans_le (add_le_add (by exact_mod_cast b) le_rfl)
#print axioms thin
#print axioms children
end
end GuardPeelSpread
