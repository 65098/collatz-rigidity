import RecordLong
import RecordEarly

/-! An explicit geometric bound for the reciprocal mass of candidate cut points. -/
namespace RecordShell
open Finset Q3ShellCount CrossScale Clock24 Q1Retention
open scoped Classical

theorem rate {h p : ℕ} (q : 10*h ≤ 19*p) :
    (21:ℝ)^h ≤ (2*(999/1000)*10)^h*(11/10)^p := by
  apply le_of_pow_le_pow_left₀ (by decide : (19:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm h, mul_comm p, pow_mul,pow_mul]
  have a : (21:ℝ)^19 ≤ (2*(999/1000)*10)^19*(11/10)^10 := by norm_num
  apply (pow_le_pow_left₀ (by positivity) a h).trans
  rw [mul_pow,←pow_mul (11/10:ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) q) (by positivity)

theorem long {L h : ℕ} {A : Finset ℕ} (l : h ≤ L) (b : A ⊆ box L)
    (e : ∀ z ∈ A, 10*h ≤ 19*odds z h) :
    (A.card : ℝ) ≤ 2^L * (999/1000:ℝ)^h := by
  let p := (10*h+18)/19
  have a : A ⊆ (box L).filter fun z => p ≤ odds z h := by
    intro z hz
    exact mem_filter.mpr ⟨b hz,by have := e z hz;unfold p;omega⟩
  have r := rate (h:=h) (p:=p) (by unfold p; omega)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 10^h*(11/10)^p)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card a)) (by positivity)).trans
  apply (RecordLong.eleven l p).trans
  apply (mul_le_mul_of_nonneg_left r (by positivity : (0:ℝ) ≤ 2^(L-h))).trans_eq
  rw [mul_pow,mul_pow]
  conv => rhs; rw [show (2:ℝ)^L = 2^(L-h)*2^h by rw [←pow_add,Nat.sub_add_cancel l]]
  ring

theorem early {x L : ℕ} {A : Finset ℕ} (h : Function.Injective (run x)) (b : A ⊆ box L)
    (e : ∀ z ∈ A, ∃ t ≤ L/100, ∃ i, run z t = S^[i] x) :
    (A.card : ℝ) ≤ 64 * (2^L * (999/1000:ℝ)^(L/100)) := by
  have r : (A.card : ℝ) ≤ 64 * 2^(9897*L/10000) := by exact_mod_cast RecordEarly.odd h b e
  apply r.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have q : 9897*L/10000 + L/100 ≤ L := by omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 999/1000) _)
    (by positivity))
  rw [div_pow,one_pow,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),←pow_add]
  exact pow_le_pow_right₀ (by norm_num) q

theorem count {x L : ℕ} {A : Finset ℕ} (h : Function.Injective (run x)) (b : A ⊆ box L)
    (e : ∀ z ∈ A, (∃ t ≤ L/100, ∃ i, run z t = S^[i] x) ∨
      10*(L/100) ≤ 19*odds z (L/100)) :
    (A.card : ℝ) ≤ 65 * (2^L * (999/1000:ℝ)^(L/100)) := by
  let B := A.filter fun z => 10*(L/100) ≤ 19*odds z (L/100)
  have s : B ⊆ A := filter_subset _ _
  have l := long (show L/100 ≤ L by omega) (s.trans b)
    (fun _ hz => (mem_filter.mp hz).2)
  have u := early h (show A \ B ⊆ box L from sdiff_subset.trans b) (by
    intro z hz
    obtain ⟨a,d⟩ := mem_sdiff.mp hz
    exact (e z a).resolve_right (fun p => d (mem_filter.mpr ⟨a,p⟩)))
  have eq : ((A \ B).card : ℝ) + B.card = A.card := by exact_mod_cast card_sdiff_add_card_eq_card s
  linarith only [l,u,eq]

theorem mass {x L : ℕ} {A : Finset ℕ} (h : Function.Injective (run x)) (b : A ⊆ box L)
    (e : ∀ z ∈ A, (∃ t ≤ L/100, ∃ i, run z t = S^[i] x) ∨
      10*(L/100) ≤ 19*odds z (L/100)) :
    (∑ z ∈ A, (1:ℝ)/z) ≤ 65 * (999/1000:ℝ)^(L/100) := by
  calc
    _ ≤ ∑ _z ∈ A, (1:ℝ)/2^L := by
      apply sum_le_sum
      intro z hz
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.mp (b hz)).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
      exact (count h b e).trans_eq (by ring)

#print axioms count
#print axioms mass
#print axioms long
#print axioms early
end RecordShell
