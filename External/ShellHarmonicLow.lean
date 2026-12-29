import FloorTime
import HarmonicCriterion

/-! The deadline loss is paid once per dyadic shell.
The restricted weak test sees only sources that reach the chosen low region. -/
namespace ShellHarmonicLow
open Finset Filter Topology FloorAll Q3ShellCount Q1Retention CrossScale
variable {B : Finset ℕ} {n k : ℕ}

def timely (k b : ℕ) := ∃ j ≤ 10*b.log2+18, run b j < 2^k

theorem late_mass (a : 3≤k) (p : ∀ b ∈ B, b%2=1 ∧ b < 2^n)
    (g : ∀ b ∈ B, wait k b.log2 b) :
    (∑ b ∈ B, (1:ℝ)/b) ≤ (n:ℝ)*fee k := by
  classical
  have z (b) (hb : b ∈ B) : b≠0 := by have := (p b hb).1; omega
  have m : Set.MapsTo Nat.log2 B (range n) :=
    fun b hb => mem_range.mpr ((Nat.log2_lt (z b hb)).mpr (p b hb).2)
  rw [←sum_fiberwise_of_maps_to m]
  apply le_trans (b:=∑ _h ∈ range n, fee k) _ (by simp)
  apply sum_le_sum
  intro h _
  let A := B.filter fun b => b.log2=h
  have w : A ⊆ late h k := by
    intro b hb
    obtain ⟨i,e⟩ := mem_filter.mp hb
    rw [←e]
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.log2_self_le (z b i),Nat.lt_log2_self⟩,g b i⟩
  apply le_trans _ (deadline a h)
  apply le_trans (b:=∑ _b ∈ A, (1:ℝ)/2^h)
  · apply sum_le_sum
    intro b hb
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (mem_Ico.mp (mem_filter.mp (w hb)).1).1)
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card w)) (by positivity)

def Weak (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ᶠ n : ℕ in atTop, ∀ B : Finset ℕ,
    (∀ b ∈ B, b%2=1 ∧ b < 2^n) → 1 ∉ B.image (S^[n]) →
    (B.image (S^[n])).card ≤ n/11 → (∀ b ∈ B, timely k b) →
    (∑ b ∈ B, (1:ℝ)/b) ≤ ε*n

theorem reduce (a : 3≤k) (p : ∀ b ∈ B, b%2=1 ∧ b < 2^n)
    (u : 1 ∉ B.image (S^[n])) (v : (B.image (S^[n])).card ≤ n/11)
    {ε : ℝ}
    (w : ∀ A : Finset ℕ, (∀ b ∈ A, b%2=1 ∧ b < 2^n) → 1 ∉ A.image (S^[n]) →
      (A.image (S^[n])).card ≤ n/11 → (∀ b ∈ A, timely k b) →
      (∑ b ∈ A, (1:ℝ)/b) ≤ ε*n) :
    (∑ b ∈ B, (1:ℝ)/b) ≤ (ε+fee k)*n := by
  classical
  let A := B.filter (timely k)
  have l : A ⊆ B := filter_subset ..
  have m : A.image (S^[n]) ⊆ B.image (S^[n]) := image_subset_image l
  have t := w A (fun b hb => p b (l hb)) (fun e => u (m e))
    ((card_le_card m).trans v) (fun _ hb => (mem_filter.mp hb).2)
  rw [←sum_filter_add_sum_filter_not B (timely k),add_mul,mul_comm (fee k)]
  apply add_le_add t
  apply late_mass a (fun b hb => p b (mem_filter.mp hb).1)
  intro b hb j hj
  exact le_of_not_gt (fun e => (mem_filter.mp hb).2 ⟨j,hj,e⟩)

theorem recover (g : ∀ k ≥ 3, Weak k) : HarmonicThin.Weak := by
  intro ε p
  obtain ⟨k,l,b⟩ := ((eventually_ge_atTop (3:ℕ)).and
    (fee_limit.eventually (gt_mem_nhds (half_pos p)))).exists
  apply (g k l (ε/2) (half_pos p)).mono
  intro n w A a u v
  exact (reduce l a u v w).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem criterion :
    (∀ k ≥ 3, Weak k) ↔ ∀ x, 0<x → GateTest.Converges x := by
  rw [←HarmonicThin.weak_iff]
  refine ⟨recover,?_⟩
  intro g _ _ ε p
  exact (g ε p).mono (fun _ h A a u v _ => h A a u v)

#print axioms late_mass
#print axioms reduce
#print axioms recover
#print axioms criterion

theorem cofinal :
    (∃ᶠ k : ℕ in atTop, Weak k) ↔ ∀ x, 0<x → GateTest.Converges x := by
  constructor
  · intro g
    apply criterion.mp
    intro k _ ε p
    obtain ⟨m,t,l⟩ := (g.and_eventually (eventually_ge_atTop k)).exists
    apply (t ε p).mono
    intro n w A a u v s
    apply w A a u v
    intro b hb
    obtain ⟨j,r,d⟩ := s b hb
    exact ⟨j,r,d.trans_le (Nat.pow_le_pow_right (by decide : 0<2) l)⟩
  intro g
  exact ((eventually_ge_atTop (3:ℕ)).mono (criterion.mpr g)).frequently

#print axioms cofinal
end ShellHarmonicLow
