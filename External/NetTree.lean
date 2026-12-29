import NetSum
namespace NetTree
open Finset Classical CrossScale NetCharge NetSum StreamClock StreamPush Filter Topology
noncomputable section
variable {P : ℕ → Prop} {L t N R : ℕ} {b : ℝ}

def tree (P : ℕ → Prop) (L : ℕ) : ℕ → Finset ℕ
  | 0 => box P 0 L
  | t+1 => pre (tree P L t)

theorem entry (h : ∀ x, P (T x) ↔ P x) (x : ℕ) :
    x ∈ tree P L t ↔ run x t < L ∧ P x := by
  induction t generalizing x with
  | zero => simp [tree,box,run]
  | succ t ih =>
    rw [tree,inverse,ih,h,Nat.add_comm t 1,Clock24.shifted]
    rfl

theorem margin (v : net P < b) :
    ∃ R : ℕ, ∀ A : Finset ℕ, range R ⊆ A → ∑ y ∈ A, part P y < b := by
  have l : Tendsto (fun A : Finset ℕ => ∑ y ∈ A, part P y) atTop (𝓝 (net P)) :=
    (paid P).hasSum
  obtain ⟨S,u⟩ := eventually_atTop.1 (l.eventually (gt_mem_nhds v))
  refine ⟨S.sup id+1,fun A a => u A ?_⟩
  intro x w
  exact a (mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) w)))

theorem installment (h : ∀ x, P (T x) ↔ P x)
    (u : ∀ A : Finset ℕ, range R ⊆ A → ∑ y ∈ A, part P y < b) (l : 2^t*R ≤ L) :
    ∑ y ∈ tree P L t, charge y < b := by
  let S := tree P L t
  have e : (range R ∪ S).filter P = S := by
    ext x
    simp only [S,mem_filter,mem_union,mem_range,entry h]
    have f (a : x < R) : run x t < L :=
      (grow x t).1.trans_lt ((Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _)).trans_le l)
    tauto
  have g := u (range R ∪ S) subset_union_left
  unfold part at g
  rw [←sum_filter,e] at g
  exact g

theorem growth (h : ∀ x, P (T x) ↔ P x)
    (u : ∀ A : Finset ℕ, range R ⊆ A → ∑ y ∈ A, part P y < b) (l : 2^t*R ≤ L) :
    amount (tree P L t) ≤ amount (box P 0 L) + t*b := by
  induction t with
  | zero => simp [tree]
  | succ t ih =>
    have a : 2^t*R ≤ L := (Nat.mul_le_mul_right R
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))).trans l
    have f := installment h u a
    rw [account] at f
    rw [tree,Nat.cast_succ]
    linarith only [ih a,f]

theorem push (h : ∀ x, P (T x) ↔ P x)
    (u : ∀ A : Finset ℕ, range R ⊆ A → ∑ y ∈ A, part P y < b)
    (l : 2^t*R ≤ L) (w : L ≤ N) :
    amount (box P L N) ≤ t*b + amount (rare t L N) := by
  have f : box P 0 N ⊆ tree P L t ∪ rare t L N := by
    intro x a
    obtain ⟨y,z⟩ := mem_filter.mp a
    by_cases v : run x t < L
    · exact mem_union_left _ ((entry h x).mpr ⟨v,z⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp y).2,le_of_not_gt v⟩)
  have s : box P 0 N = box P 0 L ∪ box P L N := by
    ext x
    simp only [box,mem_filter,mem_Ico,mem_union]
    grind
  have d : Disjoint (box P 0 L) (box P L N) := by
    apply disjoint_left.mpr
    intro x a c
    exact (mem_Ico.mp (mem_filter.mp a).1).2.not_ge (mem_Ico.mp (mem_filter.mp c).1).1
  have z := (mono f).trans (join ..)
  rw [s,show amount (box P 0 L ∪ box P L N) = amount (box P 0 L)+amount (box P L N)
    from sum_union d] at z
  linarith only [growth h u l,z]
#print axioms push
end
end NetTree
