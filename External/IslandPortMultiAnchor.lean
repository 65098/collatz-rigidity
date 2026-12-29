-- Lean 4.30.0-rc2. Late targets at disjoint windows of truncated ancestors.
import ForestTwinCost
import IslandPortVisitPack
namespace IslandPortMultiAnchor
open StripAnchor StripTarget CrossScale Classical Real
noncomputable section
def hit (Y : Table) (W t y : ℕ) :=
  run (y%2^t) (t+W) ∈ Y (t-W) W (y%2^(t-W))
def price (W : ℕ) : ℝ := 34*((W:ℝ)+1)^2 / exp (W/32768:ℝ)
def sep (W : ℕ) (U : Finset ℕ) :=
  ∀ t∈U, ∀ u∈U, t<u → t+W≤u

variable {Y : Table} {N W t : ℕ} {A : Finset ℕ}

theorem append (p : Fits Y) (l : 96≤W) (u : W≤t) (v : t≤N)
    (s : A ⊆ Finset.range (2^N)) (g : ∀ y∈A, hit Y W t y) :
    (A.card:ℝ)/2^N ≤
      ((A.image (fun y => y%2^(t-W))).card:ℝ)/2^(t-W)*price W := by
  let B := t-W
  let C := A.image (fun y => y%2^B)
  let F := fun r => hits r B W W (Y B W r)
  let U := C.sigma fun r => F r ×ˢ Finset.range (2^(N-t))
  have eq (y : ℕ) : y%2^B + 2^B*((y%2^t)/2^B)=y%2^t := by
    have z := Nat.mod_add_div (y%2^t) (2^B)
    rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.sub_le t W))] at z
  let f := fun y : ℕ => (⟨y%2^B,((y%2^t)/2^B,y/2^t)⟩ : Σ _ : ℕ, ℕ × ℕ)
  have c : A.card≤U.card := by
    apply Finset.card_le_card_of_injOn f
    · intro y m
      refine Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨y,m,rfl⟩,Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩,Finset.mem_range.mpr ?_⟩⟩
      · change (y%2^t)/2^B<2^W
        rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.add_sub_of_le u]
        exact Nat.mod_lt _ (by positivity)
      · change run (y%2^B+2^B*(y%2^t/2^B)) (B+W+W) ∈ Y B W (y%2^B)
        rw [eq,show B+W=t from Nat.sub_add_cancel u]
        exact g y m
      change y/2^t<2^(N-t)
      rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel v]
      exact Finset.mem_range.mp (s m)
    intro y _ z _ e
    have undo (y : ℕ) : (f y).1+2^B*(f y).2.1+2^t*(f y).2.2=y := by
      unfold f;dsimp;rw [eq,Nat.mod_add_div]
    exact (undo y).symm.trans (by rw [e,undo])
  have b : (A.card:ℝ)≤C.card*(price W*2^W*2^(N-t)) := by
    apply (Nat.cast_le.mpr c).trans
    unfold U
    rw [Finset.card_sigma,Nat.cast_sum]
    apply le_trans _ (le_of_eq (nsmul_eq_mul _ _))
    apply Finset.sum_le_card_nsmul
    intro r _
    rw [Finset.card_product,Finset.card_range,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold price F
    rw [div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
    exact StripProportion.uniform l (p B W r)
  change (A.card:ℝ)/2^N ≤ (C.card:ℝ)/2^B*price W
  rw [div_le_iff₀ (by positivity)]
  apply b.trans
  rw [show (2:ℝ)^N=2^B*2^W*2^(N-t) by rw [← pow_add,← pow_add,show B+W+(N-t)=N by unfold B;omega]]
  exact le_of_eq (by field_simp)
#print axioms append
end
end IslandPortMultiAnchor
