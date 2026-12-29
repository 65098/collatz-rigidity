-- Lean 4.30.0-rc2. Returns counted by the number of genuine high-gap prefixes already visited.
import ForestFast
namespace GuardFastVisits
open GuardWalkVolume GuardWalkWeight ForestReturn IslandPortReturn StripStopping DepthPool
open GuardSourceTower GuardBloomCost Classical
noncomputable section

variable (S : ℕ → Finset ℕ)
def words (K i x n : ℕ) := (fiber (ForestRatio.high S K) i x (i+(n+1))).image
  (fun y => y/2^(i+1))

theorem size (K i x n : ℕ) : (words S K i x n).card =
    (fiber (ForestRatio.high S K) i x (i+(n+1))).card := by
  apply Finset.card_image_iff.mpr
  intro y p z q e
  have d := (Finset.mem_filter.mp p).2.trans (Finset.mem_filter.mp q).2.symm
  have u := Nat.mod_add_div y (2^(i+1))
  change y/2^(i+1)=z/2^(i+1) at e
  rw [d,e,Nat.mod_add_div] at u
  exact u.symm

variable (sub : ∀ j, S j ⊆ pool j)
include sub in
theorem fits (K i x : ℕ) : Fits (words S K i x) := by
  intro n t a
  obtain ⟨y,v,rfl⟩ := Finset.mem_image.mp a
  have p := (Finset.mem_filter.mp (ForestRatio.subset sub _ _ _ _ v)).1
  rw [Finset.mem_range,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,
    show n+1+(i+1)=i+(n+1)+1 by omega]
  exact Finset.mem_range.mp (fitsPool _ p)

theorem back {K i x n t : ℕ} (v : t∈words S K i x n) :
    x+2^(i+1)*t∈ForestRatio.high S K (i+(n+1)) := by
  obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp v
  obtain ⟨m,l⟩ := Finset.mem_filter.mp p
  rwa [← l,Nat.mod_add_div]

def repeated (K T i x : ℕ) := high (words S K i x) T
def share (K T i x n : ℕ) :=
  ((repeated S K T i x n).card:ℝ)/(survivors i x (i+(n+1))).card
def sum (K T i x H : ℕ) :=
  ∑ n∈Finset.range H, share S K T i x n/(1+(StripWidths.gap i x:ℝ)+(n+1:ℕ).sqrt)

theorem past {K T i x n t : ℕ} (v : t∈repeated S K T i x n) :
    x+2^(i+1)*t∈ForestRatio.high S K (i+(n+1)) ∧
    T<((Finset.range n).filter (fun j =>
      x+2^(i+1)*(t%2^(j+1))∈ForestRatio.high S K (i+(j+1)))).card := by
  obtain ⟨a,b⟩ := Finset.mem_filter.mp v
  refine ⟨back S a,b.trans_le (Finset.card_le_card ?_)⟩
  intro j m
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,back S (Finset.mem_filter.mp m).2⟩

include sub in
theorem count (K T i x n : ℕ) :
    (repeated S K T i x n).card≤(survivors i x (i+(n+1))).card := by
  apply (Finset.card_le_card (show repeated S K T i x n⊆words S K i x n from
    Finset.filter_subset _ _)).trans
  rw [size S]
  exact (Finset.card_le_card (ForestRatio.subset sub _ _ _ _)).trans
    (inclusion (Nat.le_add_right _ _) _)

include sub in
theorem high (D : ActiveWalk.Budget) {i x : ℕ} (p : x<2^(i+1)) (q : x∉StripLaw.except i)
    (K T H : ℕ) : total (repeated S K T i x) H≤factor D*fee i x*sum S K T i x H := by
  unfold total sum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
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
  rw [b]
  apply (mul_le_mul_of_nonneg_right (sandwich D p q (n+1)).2
    (show 0≤share S K T i x n by unfold share;positivity)).trans
  have u : curve (AdjacentSmall.gap x (i+1)) (n+1) ≤
      fee i x/(1+(StripWidths.gap i x:ℝ)+(n+1:ℕ).sqrt) := by
    unfold curve fee StripWidths.gap
    rw [add_comm (1:ℝ)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (GuardWalkRich.pos D).le)
    (show 0≤share S K T i x n by unfold share;positivity)).trans
  exact le_of_eq (by ring)

include sub in
theorem cap (K T i x H : ℕ) :
    volume (ForestRatio.high S K) i x H ≤ 1+((T+1:ℕ):ℝ)+total (repeated S K T i x) (H-i-1) := by
  let f := fun n => ((fiber (ForestRatio.high S K) i x (i+n)).card:ℝ)/2^n
  apply (StripVolume.reindex _ _ _ _ f (fun _ => le_rfl)).trans
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
    (show H-i≤H-i-1+1 by omega)) (fun _ _ _ => by unfold f;positivity))
  rw [Finset.sum_range_succ',add_comm,add_assoc]
  apply add_le_add
  · unfold f
    rw [div_le_iff₀ (by positivity),one_mul]
    simpa using (show ((fiber (ForestRatio.high S K) i x (i+0)).card:ℝ)≤2^(i+0-i) by
      exact_mod_cast (Finset.card_le_card (ForestRatio.subset sub K i x (i+0))).trans
        (IslandPortRelative.trivialBound fitsPool (Nat.le_add_right _ _) x))
  apply le_trans _ (add_le_add (IslandPortReserve.lowTotal (fits S sub K i x) T (H-i-1)) le_rfl)
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  unfold mass GuardSourceTower.low repeated GuardSourceTower.high f
  rw [← add_div,← Nat.cast_add,← size S]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  simpa only [not_le] using (Finset.card_filter_add_card_filter_not
    (s:=words S K i x n) (fun y => (visits (words S K i x) n y).card≤T)).symm.le
open GuardRatioHigh
def scoreAt (A i x H : ℕ) :=
  GuardFastVisits.sum S (gap i x).sqrt (A*(gap i x+1)) i x (H-i-1)
include sub in
theorem scoreBound (D : ActiveWalk.Budget) {i x : ℕ} (p : x<2^(i+1)) (q : x∉StripLaw.except i)
    {A H : ℕ} {C : ℝ} (s : scoreAt S A i x H≤C) :
    volume S i x H≤charge D (A+2) C * fee i x := by
  let g := gap i x
  have a : (g.sqrt:ℝ)*g.sqrt≤g := by exact_mod_cast Nat.sqrt_le g
  have b : (g.sqrt:ℝ)≤g := by exact_mod_cast Nat.sqrt_le_self g
  have c : fee i x=1+(g:ℝ) := rfl
  have v : 14*((g.sqrt:ℝ)+1)*(1+D.B+g.sqrt)≤14*(4+2*D.B)*fee i x := by
    rw [c]
    nlinarith [D.pos,mul_le_mul_of_nonneg_left b (show 0≤D.B by linarith [D.pos]),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) g) (show 0≤D.B by linarith [D.pos])]
  let T := A*(g+1)
  apply (ForestRatio.split sub i x H g.sqrt).trans
  apply (add_le_add ((ForestLow.bound D p q g.sqrt H).trans v) (GuardFastVisits.cap S sub g.sqrt T i x H)).trans
  have r := (GuardFastVisits.high S sub D p q g.sqrt T (H-i-1)).trans (mul_le_mul_of_nonneg_left s
    (mul_nonneg (GuardWalkRich.pos D).le (show 0≤fee i x by rw [c];positivity)))
  unfold T at *
  unfold charge
  push_cast
  rw [c] at r ⊢
  linarith only [r,Nat.cast_nonneg (α:=ℝ) g]

#print axioms past
#print axioms scoreBound
end
end GuardFastVisits
