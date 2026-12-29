import NetPool
namespace NetGraph
open Finset Classical CrossScale NetCharge NetSum NetBad NetFinite NetPool Filter Topology
noncomputable section

def legal (N : ℕ) (S : Finset ℕ) := S ⊆ range N ∧ 0 ∉ S ∧ 1 ∉ S ∧
  ∀ x < N, T x < N → (T x ∈ S ↔ x ∈ S)
def value (S : Finset ℕ) := ∑ y ∈ S, charge y
def family (N : ℕ) := (range N).powerset.filter (legal N)

theorem member {N : ℕ} {S : Finset ℕ} : S ∈ family N ↔ legal N S := by
  rw [family,mem_filter,mem_powerset]
  exact ⟨And.right,fun v => ⟨v.1,v⟩⟩

theorem best (N : ℕ) : ∃ S, legal N S ∧ ∀ V, legal N V → value V ≤ value S := by
  have h : ∅ ∈ family N := member.mpr (by simp [legal])
  obtain ⟨S,p,g⟩ := exists_max_image _ value ⟨∅,h⟩
  exact ⟨S,member.mp p,fun V a => g V (member.mpr a)⟩

def winner (N : ℕ) := Classical.choose (best N)
def opt (N : ℕ) := value (winner N)
def bound (k : ℕ) := opt (threshold k) + StreamCost.tail k

theorem feasible (N : ℕ) : legal N (winner N) := (Classical.choose_spec (best N)).1

theorem dominates {N : ℕ} {S : Finset ℕ} (u : legal N S) : value S ≤ opt N :=
  (Classical.choose_spec (best N)).2 _ u

theorem realSet (N : ℕ) : legal N ((range N).filter E) := by
  refine ⟨filter_subset ..,?_,?_,?_⟩
  · simp [E]
  · intro a
    exact (mem_filter.mp a).2.2 ⟨0,rfl⟩
  intro x a b
  rw [mem_filter,mem_filter,mem_range,mem_range,NetBad.stable];simp only [a,b,true_and]

theorem safe {k : ℕ} (p : 1 ≤ k) : F ≤ bound k := by
  apply (remainder p).trans
  unfold bound
  apply add_le_add _ le_rfl
  unfold part
  rw [←sum_filter]
  exact dominates (realSet _)

theorem endpoint {k : ℕ} (p : 1 ≤ k) (t J : ℕ) :
    F ≤ score (range (threshold k)) t J + StreamCost.tail k :=
  (remainder p).trans (add_le_add (NetPool.safe ..) le_rfl)

theorem boundary {S : Finset ℕ} {N : ℕ} (u : legal N S) :
    value S = StreamPush.amount ((pre S).filter (fun x => N ≤ x)) -
      StreamPush.amount (S.filter (fun x => N ≤ T x)) := by
  have a : (pre S).filter (fun x => N ≤ x) = pre S \ S := by
    ext x
    rw [mem_filter,Finset.mem_sdiff,inverse]
    by_cases h : T x ∈ S
    · have p := mem_range.mp (u.1 h)
      by_cases q : x < N
      · simp [h,(u.2.2.2 x q p).mp h,q.not_ge]
      simp [h,le_of_not_gt q,show x ∉ S from fun v => q (mem_range.mp (u.1 v))]
    simp [h]
  have b : S.filter (fun x => N ≤ T x) = S \ pre S := by
    ext x
    rw [mem_filter,Finset.mem_sdiff,inverse]
    by_cases h : x ∈ S
    · have p := mem_range.mp (u.1 h)
      by_cases q : T x < N
      · simp [h,(u.2.2.2 x p q).mpr h,q.not_ge]
      simp [h,le_of_not_gt q,show T x ∉ S from fun v => q (mem_range.mp (u.1 v))]
    simp [h]
  rw [value,account,a,b]
  unfold StreamPush.amount
  have c := sum_sdiff (f:=StreamEdge.mass) (show pre S ∩ S ⊆ pre S from inter_subset_left)
  have d := sum_sdiff (f:=StreamEdge.mass) (show pre S ∩ S ⊆ S from inter_subset_right)
  rw [show pre S \ (pre S ∩ S) = pre S \ S by ext;simp] at c
  rw [show S \ (pre S ∩ S) = S \ pre S by ext;simp] at d
  linarith only [c,d]
#print axioms boundary
end
end NetGraph
