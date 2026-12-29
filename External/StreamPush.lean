import StreamFlow
namespace StreamPush
open Finset Classical CrossScale StreamEdge StreamCost
noncomputable section
variable {k t L N : ℕ} {P : ℕ → Prop} {S Z : Finset ℕ}

def amount (S : Finset ℕ) := ∑ x ∈ S, mass x
def box (P : ℕ → Prop) (L N : ℕ) := (Ico L N).filter P
def rare (t L N : ℕ) := (range N).filter fun x => L ≤ run x t

theorem nonneg (x : ℕ) : 0 ≤ mass x := div_nonneg (pos ..) (by positivity)

theorem mono {A B : Finset ℕ} (s : A ⊆ B) : amount A ≤ amount B :=
  sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => nonneg _)

theorem join (A B : Finset ℕ) : amount (A ∪ B) ≤ amount A + amount B := by
  have d : 0 ≤ amount (A ∩ B) := sum_nonneg (fun _ _ => nonneg _)
  have e : amount (A ∪ B)+amount (A ∩ B)=amount A+amount B := sum_union_inter
  linarith only [d,e]

theorem step (q : 1≤k) (h : ∀ x ∈ S, 2^(4*k) ≤ x) {B : Finset ℕ}
    (g : ∀ x ∈ S, T x ∈ B) (p : ∀ x ∈ B, 0<x) :
    amount S ≤ amount B + tail k := by
  have a := budget q h
  unfold delta at a
  rw [sum_sub_distrib] at a
  unfold amount
  linarith only [StreamFlow.collect p g,a]

theorem iterate (q : 1≤k) (h : ∀ x, P x → 2^(4*k) ≤ x)
    (p : ∀ z ∈ Z, 0<z) (g : ∀ x, P x → P (T x) ∨ T x ∈ Z)
    (r : ∀ x ∈ S, P x) (w : ∀ x ∈ S, run x t < L) :
    amount S ≤ amount (box P 0 L) + t*(amount Z + tail k) := by
  induction t generalizing S with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact mono fun x u => mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,w x u⟩,r x u⟩
  | succ t ih =>
    let B := (S.image T).filter P
    have a (x) (u : x ∈ B) : P x := (mem_filter.mp u).2
    have b (x) (u : x ∈ B) : run x t < L := by
      obtain ⟨y,v,rfl⟩ := mem_image.mp (mem_filter.mp u).1
      have f := w y v
      rw [Nat.add_comm t 1,Clock24.shifted] at f
      exact f
    have d : ∀ x ∈ B ∪ Z, 0<x := by
      intro x u
      rcases mem_union.mp u with v|v
      · exact (Nat.two_pow_pos _).trans_le (h x (a x v))
      exact p x v
    have f : ∀ x ∈ S, T x ∈ B ∪ Z := by
      intro x u
      rcases g x (r x u) with v|v
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_image_of_mem T u,v⟩)
      exact mem_union_right _ v
    have j := step q (fun x u => h x (r x u)) f d
    push_cast
    linarith only [j,join B Z,ih a b]

theorem push (q : 1≤k) (h : ∀ x, P x → 2^(4*k) ≤ x)
    (p : ∀ z ∈ Z, 0<z) (g : ∀ x, P x → P (T x) ∨ T x ∈ Z)
    (t : ℕ) (d : L ≤ N) :
    amount (box P L N) ≤ t*(amount Z + tail k) + amount (rare t L N) := by
  let A := box P 0 N
  let B := A.filter fun x => run x t < L
  have f : A ⊆ B ∪ rare t L N := by
    intro x a
    by_cases v : run x t < L
    · exact mem_union_left _ (mem_filter.mpr ⟨a,v⟩)
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_range.mpr (mem_Ico.mp (mem_filter.mp a).1).2,le_of_not_gt v⟩)
  have s : A = box P 0 L ∪ box P L N := by
    ext x
    simp only [A,box,mem_filter,mem_Ico,mem_union]
    grind
  have e : Disjoint (box P 0 L) (box P L N) := by
    simp only [disjoint_left,box,mem_filter,mem_Ico]
    grind
  have u := (mono f).trans (join ..)
  have v : amount A = amount (box P 0 L) + amount (box P L N) := by
    rw [s,amount,sum_union e];rfl
  have i := iterate (S:=B) (L:=L) (t:=t) q h p g
    (fun x a => (mem_filter.mp (mem_filter.mp a).1).2) (fun x a => (mem_filter.mp a).2)
  linarith only [u,v,i]
#print axioms push
end
end StreamPush
