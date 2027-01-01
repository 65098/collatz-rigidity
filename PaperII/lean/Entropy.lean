import Counts
noncomputable section
namespace Assembly
open Finset ActualSet RankAudit Real Curvature
def approx (H : ℕ) := (log 2 - ∑ i ∈ range H, limitingCost i) / log 2
def bits (T : Finset ℕ) := log (products T).card / log 2
def fudge (H : ℕ) (e : ℝ) := log (1+H/e)/log 2
theorem extraBound {a H N : ℕ} (small : a ≤ H*N) {e : ℝ} (he : 0 < e) :
    log (1+(a:ℝ)/6) ≤ log (1+H/e) + e*N := by
  have v : (a:ℝ) ≤ H*(N:ℝ) := by exact_mod_cast small
  have u : ((H:ℝ)/e)*(e*N) = H*(N:ℝ) := by field_simp
  have p := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+e*N)
  calc
    _ ≤ log ((1+H/e)*(1+e*N)) := by
      apply log_le_log (by positivity)
      nlinarith [show 0 ≤ (H:ℝ)/e by positivity,show 0 ≤ e*N by positivity]
    _ ≤ _ := by rw [log_mul (by positivity) (by positivity)]; linarith

theorem prodPos (T : Finset ℕ) : 0 < ((products T).card : ℝ) := by
  exact_mod_cast card_pos.mpr (show (products T).Nonempty from
    ⟨1,mem_image.mpr ⟨∅,by simp,by simp⟩⟩)

theorem entropyBound {T : Finset ℕ} {P : ℕ} (htp : Pos T) (ho : OnlyOdd T)
    (hp : 3 ≤ P) (s : Sep P T) (H : ℕ) {e : ℝ} (he : 0 < e) :
    |bits T - T.card * approx H| ≤
    3*((smooth P T).card : ℝ) + 8*(breaks T).card + 3*H*(holes T).card +
      (3*(1/3:ℝ)^H+e/log 2)*T.card + fudge H e := by
  let G := keep P H T
  let h := fun q : base P T => ht T H q
  let δ := 2*((breaks T).card:ℝ) + (T.card - (G.card:ℝ))
  have inc : G ⊆ T := sub _ _ _
  have le := card_le_card inc
  have d : (G.card:ℝ) ≤ T.card := by exact_mod_cast le
  have cnt (j : ℕ) : counts univ h j = ((layer G j).card:ℝ) := by
    unfold G
    rw [layerCard htp hp s,counts,Nat.cast_sum]
  have c0 : counts univ h 0 = G.card := cnt 0
  have b (q : base P T) : h q ≤ H := (spec _ _ _).1
  have a := transfer univ h H (fun q _ => b q) (fun j => (T.card:ℝ)*(1/3:ℝ)^j) δ
    (by unfold δ; have := sub_nonneg.mpr d; positivity)
    (fun i _ => by rw [cnt]; exact diffStats ho inc _)
  rw [c0] at a
  simp only [mul_assoc,← Finset.mul_sum] at a
  have ex : Q3Column.extra h ≤ H*T.card := by
    have eq : ∑ q, h q = G.card := by
      simpa [h] using (layerCard htp hp s H 0).symm
    apply le_trans _ (Nat.mul_le_mul_left H le)
    rw [← eq,mul_sum]
    exact sum_le_sum fun i _ => Nat.mul_le_mul (b i) (Nat.sub_le _ _)
  have id : log (products G).card = (∑ i, weight (h i)) + log (1+(Q3Column.extra h:ℝ)/6) := by
    unfold G keep
    rw [index _ _ _ (privateBase htp hp s),Q3Column.logarithm _ _ _ (privateBase htp hp s)]
    rfl
  obtain ⟨lo,hi⟩ := deletion inc
  have lo' := log_le_log (prodPos G) (show ((products G).card:ℝ) ≤ (products T).card by exact_mod_cast lo)
  have hi' := log_le_log (prodPos T) (show ((products T).card:ℝ) ≤ (products G).card*(2:ℝ)^(T.card-G.card)
    by exact_mod_cast hi)
  rw [log_mul (prodPos G).ne' (by positivity),log_pow,Nat.cast_sub le] at hi'
  have l := log_pos (by norm_num : (1:ℝ)<2)
  have bd : |bits T - T.card * approx H| ≤
      2*(breaks T).card + 3*(T.card-(G.card:ℝ)) + (log (1+H/e)+e*T.card)/log 2 := by
    unfold bits approx
    rw [abs_le]
    obtain ⟨a1,a2⟩ := abs_le.mp a
    unfold δ at a1 a2
    unfold limitingCost
    have pos := log_nonneg (show (1:ℝ) ≤ 1+(Q3Column.extra h:ℝ)/6 by simp; positivity)
    have dl := mul_nonneg (sub_nonneg.mpr d) l.le
    generalize eqc : log (1+H/e) = C
    have eb := extraBound ex he
    have cp : 0 ≤ log (1+H/e) := log_nonneg (by simp; positivity)
    rw [eqc] at eb cp
    constructor <;> field_simp <;> linarith [extraBound ex he,show (0:ℝ) ≤ log (1+H/e) from
      log_nonneg (by simp; positivity),show 0 ≤ e*T.card by positivity]
  have rem : (T.card:ℝ)-G.card ≤ ((smooth P T).card :ℝ) + (layer T H).card + (holes T).card*(H:ℝ) := by
    rw [← Nat.cast_sub le]
    exact_mod_cast removed htp hp H
  apply bd.trans
  unfold fudge
  rw [add_div]
  linarith [(abs_le.mp (layerStats T ho H).2.2).2,show e*T.card/log 2 = e/log 2*T.card by ring]
