import PaperSize
import PaperTernary
import PaperEnergy
import Mathlib.Tactic

namespace IntentAudit
open Q1Retention

/-- Real cutoff as in Paper I, retaining the exact depth witness. -/
theorem size_real {y r d : ℕ} {X : ℝ}
    (o : y % 2 = 1) (u : y % 3 ≠ 0) (le : r ≤ d)
    (h : (64/3 : ℝ)^r * y ≤ X) :
    ∃ A : Finset ℕ, A.card = 2^r ∧ ∀ x ∈ A,
      1 ≤ x ∧ (x : ℝ) ≤ X ∧ Nat.Coprime x 6 ∧ S^[r] x = y ∧
      ∃ j ≤ d, S^[j] x = y := by
  obtain ⟨A, c, spec⟩ := PaperSize.generation o u r
  refine ⟨A, c, ?_⟩
  intro x hx
  obtain ⟨odd,unit,b,e⟩ := spec x hx
  have bd : (3:ℝ)^r * x ≤ (64:ℝ)^r * y := by exact_mod_cast b
  have realBound : (x:ℝ) ≤ X := by
    apply le_trans _ h
    rw [div_pow, div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm (x:ℝ)])
  have cop : Nat.Coprime x 6 := by
    have p : Nat.Coprime x 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
    have q : Nat.Coprime x 3 := by
      rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
      omega
    exact p.mul_right q
  exact ⟨by omega,realBound,cop,e,r,le,e⟩

theorem floor_obstruction :
    (64/3 : ℝ)^1 * 5 ≤ 427/4 ∧
    ¬ ((64:ℕ)^1 * 5 ≤ 3^1 * ⌊(427/4 : ℝ)⌋₊) := by
  norm_num

#print axioms size_real
#print axioms floor_obstruction
end IntentAudit

namespace IntentAudit
open Q1Retention
open scoped Classical
noncomputable section

def tree (y b d : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.range (⌊X⌋₊ + 1)).filter (fun x =>
    1 ≤ x ∧ (x:ℝ) ≤ X ∧ Nat.Coprime x 6 ∧ ∃ r, b ≤ r ∧ r ≤ d ∧ S^[r] x = y)

theorem member {x y b d : ℕ} {X : ℝ} (px : 1 ≤ X) :
    x ∈ tree y b d X ↔ PaperTernary.band y b d ⌊X⌋₊ x := by
  have eq : x ≤ ⌊X⌋₊ ↔ (x:ℝ) ≤ X := Nat.le_floor_iff (by linarith)
  have unit : Nat.Coprime x 6 ↔ x%2=1 ∧ x%3≠0 := by
    rw [show 6 = 2 * 3 by decide, Nat.coprime_mul_iff_right, @Nat.coprime_comm x 2,
      @Nat.coprime_comm x 3, Nat.prime_two.coprime_iff_not_dvd, Nat.prime_three.coprime_iff_not_dvd]
    omega
  simp only [tree,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,unit,PaperTernary.band,← eq]
  exact ⟨fun ⟨a,_,_,⟨p,q⟩,r⟩ => ⟨p,q,a,r⟩,
    fun ⟨p,q,a,r⟩ => ⟨a,by omega,a,⟨p,q⟩,r⟩⟩

theorem real_pair_count {y b d : ℕ} {X : ℝ} (px : 1 ≤ X)
    (h : 4*(3:ℝ)^(2*d)*(3/2:ℝ)^d < y)
    (k : 2*(3:ℝ)^d*X*(3/2:ℝ)^d < 2^b*(y:ℝ)^2) :
    TreeSidon.Sidon (· ∈ tree y b d X) ∧
    PaperEnergy.energy (tree y b d X) =
      2*(tree y b d X).card^2 - (tree y b d X).card := by
  have l := Nat.floor_le (show 0 ≤ X by linarith)
  have m : 2*(3:ℝ)^d*↑⌊X⌋₊*(3/2:ℝ)^d < 2^b*(y:ℝ)^2 := by
    apply lt_of_le_of_lt _ k
    gcongr
  have s : TreeSidon.Sidon (· ∈ tree y b d X) := by
    have eq : (fun x => x ∈ tree y b d X) = PaperTernary.band y b d ⌊X⌋₊ :=
      funext fun _ => propext (member px)
    rw [eq]
    intro a b₁ c e
    exact PaperTernary.bandBound h m
  exact ⟨s,PaperEnergy.exact_formula s⟩

#print axioms real_pair_count
end
end IntentAudit

namespace IntentAudit
open Q1Retention

theorem original_membership {x y b d : ℕ} {X : ℝ} :
    x ∈ tree y b d X ↔ 1 ≤ x ∧ (x:ℝ) ≤ X ∧ Nat.Coprime x 6 ∧
      ∃ r, b ≤ r ∧ r ≤ d ∧ S^[r] x = y := by
  simp only [tree,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  exact ⟨And.right,fun a => ⟨Nat.le_floor a.2.1,a⟩⟩

theorem real_tree_size {y r d : ℕ} {X : ℝ}
    (o : y % 2 = 1) (u : y % 3 ≠ 0) (le : r ≤ d)
    (h : (64/3 : ℝ)^r * y ≤ X) :
    2^r ≤ (tree y 0 d X).card := by
  obtain ⟨A,c,spec⟩ := size_real o u le h
  rw [← c]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨p,q,v,e,_⟩ := spec x hx
  exact original_membership.mpr ⟨p,q,v,r,Nat.zero_le r,le,e⟩

#print axioms original_membership
#print axioms real_tree_size
end IntentAudit
#print axioms IntentAudit.member
