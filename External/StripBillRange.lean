-- Lean 4.30.0-rc2. Uniform in the table of exits and the length of the height window.
import ActiveExit
import StripLaw
namespace StripBillRange
open GuardSourceTower GuardBloomCost SummitResidue Classical PrimitiveRoots
noncomputable section

def weight (A : ℕ → Finset ℕ) (N : ℕ) :=
  ∑ i∈Finset.range N, ∑ x∈A i, (x:ℝ)⁻¹
def inside (S : ℕ → Finset ℕ) (r H : ℕ) :=
  Fits S ∧ ∀ i, ∀ x∈S i, H^2+r≤ i ∧ 2^i≤x ∧ ActiveExit.splitExit r x

theorem rare {S : ℕ → Finset ℕ} {r H : ℕ} (p : inside S r H) (k N : ℕ) (m : H^2≤N) :
    GuardBloomCost.total (low S k) N ≤ ((k:ℝ)+1)*((tally (Bad (H^2)) (2^(H^2)):ℝ)/2^(H^2)) := by
  let A := Finset.range (2^N)
  let B := A.filter fun y => Bad (H^2) (y%2^(H^2))
  have one (i) (a : i∈Finset.range N) :
      mass (low S k) i * 2^N ≤ ∑ x∈A, if x%2^(i+1)∈low S k i then (1:ℝ) else 0 := by
    have t : i+1≤N := Finset.mem_range.mp a
    have w := lift (S:=low S k i) ((Finset.filter_subset _ _).trans (p.1 i)) t
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    unfold mass
    rw [div_mul_eq_mul_div,mul_div_assoc,← show (2:ℝ)^(N-(i+1))=2^N/2^(i+1) by
        rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel t]]
    exact_mod_cast w
  have points (y) (l : y∈A) :
      (∑ i∈Finset.range N, if y%2^(i+1)∈low S k i then (1:ℝ) else 0)
        ≤ if y∈B then (k:ℝ)+1 else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    by_cases e : y∈B
    · rw [if_pos e];exact_mod_cast GuardSourceTower.cap S k N y
    rw [if_neg e]
    have z : visits (low S k) N y=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i v
      obtain ⟨j,b,u⟩ := p.2 i _ (Finset.mem_filter.mp (Finset.mem_filter.mp v).2).1
      have q := ActiveExit.badWord ((Nat.pow_le_pow_right (by decide : 0<2) j).trans b) u
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : H^2≤ i+1))] at q
      exact e (Finset.mem_filter.mpr ⟨l,q⟩)
    change ((visits (low S k) N y).card:ℝ)≤0
    simp [z]
  have count : (B.card:ℝ)=2^(N-H^2)*(tally (Bad (H^2)) (2^(H^2)):ℝ) := by
    have eq := AdjacentSmall.repeatCount (Bad (H^2)) (2^(H^2)) (Nat.two_pow_pos _) (2^(N-H^2))
    rw [← pow_add,Nat.sub_add_cancel m] at eq
    rw [← StripLaw.count]
    exact_mod_cast eq
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^N)
  unfold GuardBloomCost.total
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum one).trans
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum points).trans
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have z : A.filter (fun x => x∈B)=B := by
    ext x
    exact ⟨fun a => (Finset.mem_filter.mp a).2,fun a =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a).1,a⟩⟩
  rw [z,count,show (2:ℝ)^N=2^(N-H^2)*2^(H^2) by rw [← pow_add,Nat.sub_add_cancel m]]
  exact le_of_eq (by field_simp)

theorem first : ∃ C : ℝ, 0≤C ∧ ∀ {S : ℕ → Finset ℕ} {r H : ℕ}, inside S r H →
    1≤H → ∀ k N : ℕ, H^2≤N → H*weight (low S k) N ≤ C*((k:ℝ)+1) := by
  obtain ⟨C,p,q⟩ := ActiveWalk.allBad
  refine ⟨2*C,by positivity,?_⟩
  intro S r H u h k N m
  have b : weight (low S k) N ≤ 2*GuardBloomCost.total (low S k) N := by
    unfold weight GuardBloomCost.total
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply le_trans (Finset.sum_le_card_nsmul _ _ ((2:ℝ)^i)⁻¹ ?_)
    · unfold mass;rw [nsmul_eq_mul,pow_succ];exact le_of_eq (by field_simp)
    intro x v
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity : 0<(2:ℝ)^i)
      (show (2:ℝ)^i ≤ (x:ℝ) by exact_mod_cast (u.2 i x (Finset.mem_filter.mp v).1).2.1)
  have g := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left
    (rare u k N m) (by norm_num))) (Nat.cast_nonneg (α:=ℝ) H)
  linarith only [g,mul_le_mul_of_nonneg_right (q H h) (by positivity : 0≤(k:ℝ)+1)]

#print axioms rare
#print axioms first
end
end StripBillRange
