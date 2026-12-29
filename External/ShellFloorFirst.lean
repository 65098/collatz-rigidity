import ShellTargetFirst
import ShellFloor

/-! First arrivals at permanent floors. The chosen depth can vary with
the target, since equal cut points force equal future minima. -/
namespace ShellFloorFirst
open Finset Q1Retention RecordEncode PeriodPropagation NearShare ShellInput CrossScale
open ShellTargetFirst (first residual retain)
variable {L b c u : ℕ} {y n : ℕ → ℕ} {B : Finset ℕ}

def valid (L : ℕ) (y n : ℕ → ℕ) (b : ℕ) : Prop :=
  b%2=1 ∧ first (y b) b (n (y b)) ∧ 2^L ≤ y b ∧
    (∀ i, y b ≤ run (y b) i) ∧ ∀ i ≤ n (y b), y b ≤ S^[i] b

theorem lower (a : valid L y n b) (j : ℕ) :
    y b ≤ S^[j] (z L b (n (y b))) := by
  rw [z, ← Function.iterate_add_apply]
  rcases le_total (j + t L b (n (y b))) (n (y b)) with h|h
  · exact a.2.2.2.2 _ h
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le h
  rw [e, Nat.add_comm, Function.iterate_add_apply, a.2.1.1]
  obtain ⟨d, _, p⟩ := reach (y b) (lt_of_lt_of_le (by positivity) a.2.2.1) k
  rw [← p]
  exact a.2.2.2.1 d

theorem agree (a : valid L y n b) (d : valid L y n c)
    (e : z L b (n (y b)) = z L c (n (y c))) : y b = y c := by
  apply le_antisymm
  · have v := lower a (r L c (n (y c)))
    rwa [e, (residual d.2.1 L).1] at v
  have v := lower d (r L b (n (y b)))
  rwa [← e, (residual a.2.1 L).1] at v

theorem common (l : 0<L) (a : ∀ b ∈ B, valid L y n b)
    (e : u ∈ B.image (fun b => z L b (n (y b)))) :
    (∑ b ∈ B.filter (fun b => z L b (n (y b)) = u), weight b (n (y b)) / b) ≤
      4 * NearMix.C * (L:ℝ)^3 * (1/(u:ℝ)) := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp e
  let A := B.filter (fun b => z L b (n (y b)) = z L c (n (y c)))
  have eq (b) (hb : b ∈ A) : y b = y c :=
    agree (a b (mem_filter.mp hb).1) (a c hc) (mem_filter.mp hb).2
  have q (b) (hb : b ∈ A) : b%2=1 ∧ first (y c) b (n (y c)) := by
    have w := a b (mem_filter.mp hb).1
    rw [← eq b hb]
    exact ⟨w.1, w.2.1⟩
  have v : c ∈ A := mem_filter.mpr ⟨hc,rfl⟩
  have d := ShellTargetFirst.common l q (mem_image_of_mem (fun b => z L b (n (y c))) v)
  have all (b) (hb : b ∈ A) : z L b (n (y c)) = z L c (n (y c)) := by
    simpa only [eq b hb] using (mem_filter.mp hb).2
  rw [filter_true_of_mem all] at d
  apply le_trans _ d
  exact le_of_eq (sum_congr rfl fun b hb => by rw [eq b hb])

theorem share (l : 0<L) (a : ∀ b ∈ B, valid L y n b) :
    (∑ b ∈ B, weight b (n (y b)) / b) ≤ 4 * NearMix.C * (L:ℝ)^3 *
      ∑ u ∈ B.image (fun b => z L b (n (y b))), 1/(u:ℝ) := by
  rw [←sum_fiberwise_of_maps_to (g:=fun b => z L b (n (y b)))
    (t:=B.image (fun b => z L b (n (y b)))) (fun b hb => mem_image_of_mem _ hb),mul_sum]
  exact sum_le_sum (fun _ e => common l a e)

theorem total (l : 64≤L)
    (q : ∀ b ∈ B, b%2=1 ∧ first (y b) b (n (y b)) ∧ 2^L ≤ y b ∧
      (∀ i, y b ≤ run (y b) i) ∧ ∀ i ≤ n (y b), y b ≤ S^[i] b) :
    saved*(∑ b ∈ B, (1:ℝ)/b) ≤ cost L := by
  have a : ∀ b ∈ B, valid L y n b := q
  apply le_trans (b:=∑ b ∈ B, weight b (n (y b)) / (b:ℝ))
  · rw [mul_sum]
    apply sum_le_sum
    intro b hb
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (retain (a b hb).1 (a b hb).2.1) (by positivity)
  apply (share (by omega : 0<L) a).trans
  unfold cost
  have c := NearMix.base_pos.trans_le NearMix.le_C
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ShellFloor.large l
  · intro u hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have o := (a b hb).1
    exact ⟨y b,(a b hb).2.2.2.1,PeriodSpine.oddIter (by omega) o _,r L b (n (y b)),
      (Classical.choose_spec (NearSplit.split L b (n (y b)))).2.2,(residual (a b hb).2.1 L).1⟩
  intro u hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
  exact (a b hb).2.2.1.trans (lower (a b hb) 0)

#print axioms agree
#print axioms share
#print axioms total
end ShellFloorFirst
