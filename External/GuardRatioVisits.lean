-- Lean 4.30.0-rc2. Returns counted by the number of genuine high-gap prefixes already visited.
import GuardRatioGrid
namespace GuardRatioVisits
open GuardWalkVolume GuardWalkWeight ForestReturn IslandPortReturn StripStopping DepthPool
open GuardSourceTower GuardBloomCost Classical
noncomputable section

def words (K i x n : ℕ) := (fiber (StripVolume.high K) i x (i+(n+1))).image
  (fun y => y/2^(i+1))

theorem size (K i x n : ℕ) : (words K i x n).card =
    (fiber (StripVolume.high K) i x (i+(n+1))).card := by
  apply Finset.card_image_iff.mpr
  intro y p z q e
  have d := (Finset.mem_filter.mp p).2.trans (Finset.mem_filter.mp q).2.symm
  have u := Nat.mod_add_div y (2^(i+1))
  change y/2^(i+1)=z/2^(i+1) at e
  rw [d,e,Nat.mod_add_div] at u
  exact u.symm

theorem fits (K i x : ℕ) : Fits (words K i x) := by
  intro n t a
  obtain ⟨y,v,rfl⟩ := Finset.mem_image.mp a
  have p := (Finset.mem_filter.mp (GuardRatioHigh.subset _ _ _ _ v)).1
  rw [Finset.mem_range,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,
    show n+1+(i+1)=i+(n+1)+1 by omega]
  exact Finset.mem_range.mp (fitsPool _ p)

theorem back {K i x n t : ℕ} (v : t∈words K i x n) :
    x+2^(i+1)*t∈StripVolume.high K (i+(n+1)) := by
  obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp v
  obtain ⟨m,l⟩ := Finset.mem_filter.mp p
  rwa [← l,Nat.mod_add_div]

def repeated (K T i x : ℕ) := high (words K i x) T
def share (K T i x n : ℕ) :=
  ((repeated K T i x n).card:ℝ)/(survivors i x (i+(n+1))).card
def sum (K T i x H : ℕ) :=
  ∑ n∈Finset.range H, share K T i x n/(1+(StripWidths.gap i x:ℝ)+(n+1:ℕ).sqrt)

theorem past {K T i x n t : ℕ} (v : t∈repeated K T i x n) :
    x+2^(i+1)*t∈StripVolume.high K (i+(n+1)) ∧
    T<((Finset.range n).filter (fun j =>
      x+2^(i+1)*(t%2^(j+1))∈StripVolume.high K (i+(j+1)))).card := by
  obtain ⟨a,b⟩ := Finset.mem_filter.mp v
  refine ⟨back a,b.trans_le (Finset.card_le_card ?_)⟩
  intro j m
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,back (Finset.mem_filter.mp m).2⟩

theorem count (K T i x n : ℕ) :
    (repeated K T i x n).card≤(survivors i x (i+(n+1))).card := by
  apply (Finset.card_le_card (show repeated K T i x n⊆words K i x n from
    Finset.filter_subset _ _)).trans
  rw [size]
  exact (Finset.card_le_card (GuardRatioHigh.subset _ _ _ _)).trans
    (inclusion (Nat.le_add_right _ _) _)

theorem high (D : ActiveWalk.Budget) {i x : ℕ} (p : x<2^(i+1)) (q : x∉StripLaw.except i)
    (K T H : ℕ) : total (repeated K T i x) H≤factor D*fee i x*sum K T i x H := by
  unfold total sum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have b : mass (repeated K T i x) n = StripLaw.portion i x (n+1)*share K T i x n := by
    unfold share survivors mass
    rw [Nat.add_sub_cancel_left]
    unfold StripLaw.portion
    have g := count K T i x n
    unfold survivors at g
    rw [Nat.add_sub_cancel_left] at g
    by_cases z : (StripHoles.live i (n+1) (i+1+(n+1)) x).card=0
    · simp [z,Nat.eq_zero_of_le_zero (g.trans z.le)]
    field_simp
  rw [b]
  apply (mul_le_mul_of_nonneg_right (sandwich D p q (n+1)).2
    (show 0≤share K T i x n by unfold share;positivity)).trans
  have u : curve (AdjacentSmall.gap x (i+1)) (n+1) ≤
      fee i x/(1+(StripWidths.gap i x:ℝ)+(n+1:ℕ).sqrt) := by
    unfold curve fee StripWidths.gap
    rw [add_comm (1:ℝ)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (GuardWalkRich.pos D).le)
    (show 0≤share K T i x n by unfold share;positivity)).trans
  exact le_of_eq (by ring)

theorem cap (K T i x H : ℕ) :
    volume (StripVolume.high K) i x H ≤ 1+((T+1:ℕ):ℝ)+total (repeated K T i x) H := by
  let f := fun n => ((fiber (StripVolume.high K) i x (i+n)).card:ℝ)/2^n
  apply (StripVolume.reindex _ _ _ _ f (fun _ => le_rfl)).trans
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
    (show H-i≤H+1 by omega)) (fun _ _ _ => by unfold f;positivity))
  rw [Finset.sum_range_succ',add_comm,add_assoc]
  apply add_le_add
  · unfold f
    rw [div_le_iff₀ (by positivity),one_mul]
    simpa using (show ((fiber (StripVolume.high K) i x (i+0)).card:ℝ)≤2^(i+0-i) by
      exact_mod_cast (Finset.card_le_card (GuardRatioHigh.subset K i x (i+0))).trans
        (IslandPortRelative.trivialBound fitsPool (Nat.le_add_right _ _) x))
  apply le_trans _ (add_le_add (IslandPortReserve.lowTotal (fits K i x) T H) le_rfl)
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  unfold mass GuardSourceTower.low repeated GuardSourceTower.high f
  rw [← add_div,← Nat.cast_add,← size]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  simpa only [not_le] using (Finset.card_filter_add_card_filter_not
    (s:=words K i x n) (fun y => (visits (words K i x) n y).card≤T)).symm.le
#print axioms past
#print axioms high
#print axioms cap
end
end GuardRatioVisits
