import FloorCanonical
import FloorZeroOne

/-! A computable finite variation bound for binary labels. Pair meetings
are asynchronous. A repeated visit to one edge by one source costs once. -/
namespace FloorGradient
open Finset CrossScale Q3ShellCount FloorCanonical FloorMeet
variable {h D x y z : ℕ} {f : ℕ → Bool}

def mass (f : ℕ → Bool) (h : ℕ) := ((box h).filter fun x => f x=true).card
def separate (h D : ℕ) := (box h ×ˢ box h).filter fun p =>
  ¬(path D p.1 ∩ path D p.2).Nonempty
def changed (f : ℕ → Bool) (h D : ℕ) := (box h).filter fun x =>
  ∃ i ∈ range D, f (run x i) ≠ f (run x (i+1))
def opposite (f : ℕ → Bool) (h : ℕ) := (box h ×ˢ box h).filter fun p => f p.1 ≠ f p.2

theorem mem (a : x ∈ box h) (b : y ∈ box h) :
    (x,y) ∈ separate h D ↔ ¬byTime D x y := by
  rw [separate,mem_filter,mem_product,and_iff_right ⟨a,b⟩]
  apply not_congr
  constructor
  · rintro ⟨z,r⟩
    obtain ⟨l,m⟩ := mem_inter.mp r
    obtain ⟨i,p,u⟩ := mem_image.mp l
    obtain ⟨j,q,v⟩ := mem_image.mp m
    exact ⟨i,Nat.le_of_lt_succ (mem_range.mp p),j,Nat.le_of_lt_succ (mem_range.mp q),u.trans v.symm⟩
  rintro ⟨i,p,j,q,e⟩
  exact ⟨_,mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le p),e⟩,
    mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le q),rfl⟩⟩⟩

theorem kept (a : x ∈ box h) (p : x ∉ changed f h D) {i : ℕ} (l : i≤D) :
    f x = f (run x i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    apply (ih (by omega)).trans
    exact of_not_not (fun n => p (mem_filter.mpr ⟨a,i,mem_range.mpr l,n⟩))

theorem cover (f : ℕ → Bool) (h D : ℕ) :
    opposite f h ⊆ separate h D ∪ (changed f h D ×ˢ box h) ∪ (box h ×ˢ changed f h D) := by
  rintro ⟨x,y⟩ g
  obtain ⟨p,d⟩ := mem_filter.mp g
  obtain ⟨a,b⟩ := mem_product.mp p
  by_cases u : x ∈ changed f h D
  · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_product.mpr ⟨u,b⟩))))
  by_cases v : y ∈ changed f h D
  · exact mem_union.mpr (.inr (mem_product.mpr ⟨a,v⟩))
  refine mem_union.mpr (.inl (mem_union.mpr (.inl ((mem a b).mpr ?_))))
  rintro ⟨i,l,j,r,e⟩
  exact d ((kept a u l).trans ((congrArg f e).trans (kept b v r).symm))

theorem count (f : ℕ → Bool) (h : ℕ) :
    (opposite f h).card = 2*mass f h*(2^h-mass f h) := by
  let A := (box h).filter fun x => f x=true
  let B := (box h).filter fun x => ¬ f x=true
  have s : B.card=2^h-A.card := by
    have e : A.card+B.card=2^h := (card_filter_add_card_filter_not _).trans (FloorZeroOne.size h)
    omega
  have d : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    apply disjoint_left.mpr
    exact fun _ a b => (mem_filter.mp (mem_product.mp b).1).2 (mem_filter.mp (mem_product.mp a).1).2
  have e : opposite f h = (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext ⟨x,y⟩
    simp only [opposite,mem_filter,mem_product,mem_union,A,B]
    cases f x <;> cases f y <;> simp
  rw [e,card_union_of_disjoint d,card_product,card_product,s]
  change _ = 2*A.card*(2^h-A.card)
  ring

theorem bound (f : ℕ → Bool) (h D : ℕ) :
    2*mass f h*(2^h-mass f h) ≤ (separate h D).card+2*2^h*(changed f h D).card := by
  rw [←count]
  apply (card_le_card (cover f h D)).trans
  apply (card_union_le ..).trans
  apply (Nat.add_le_add_right (card_union_le ..) _).trans
  rw [card_product,card_product,FloorZeroOne.size]
  exact le_of_eq (by ring)

def starts (h D z : ℕ) := (box h).filter fun x => z ∈ (range D).image (run x)
def edges (h D : ℕ) := (box h).biUnion fun x => (range D).image (run x)
def frontier (f : ℕ → Bool) (h D : ℕ) := (edges h D).filter fun z => f z ≠ f (T z)
def weight (h D z : ℕ) := (starts h D z).card

theorem decompose (f : ℕ → Bool) (h D : ℕ) :
    changed f h D = (frontier f h D).biUnion (starts h D) := by
  ext x
  rw [changed,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨a,i,p,e⟩
    have w : run x i ∈ (range D).image (run x) := mem_image_of_mem _ p
    exact ⟨run x i,mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,a,w⟩,e⟩,mem_filter.mpr ⟨a,w⟩⟩
  rintro ⟨z,r,m⟩
  obtain ⟨a,b⟩ := mem_filter.mp m
  obtain ⟨i,t,rfl⟩ := mem_image.mp b
  exact ⟨a,i,t,(mem_filter.mp r).2⟩

theorem weighted (f : ℕ → Bool) (h D : ℕ) :
    2*mass f h*(2^h-mass f h) ≤ (separate h D).card+
      2*2^h*(∑ z ∈ frontier f h D, weight h D z) := by
  apply (bound f h D).trans
  rw [decompose]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ card_biUnion_le) _

/-- The first crossing assigns each changed source to one edge only. -/
def first (f : ℕ → Bool) (h D z : ℕ) :=
  (box h).filter fun x => ∃ i ∈ range D, run x i=z ∧
    ∀ j ∈ range i, f (run x j)=f (run x (j+1))

theorem exact (f : ℕ → Bool) (h D : ℕ) :
    (changed f h D).card = ∑ z ∈ frontier f h D, (first f h D z).card := by
  have e : changed f h D = (frontier f h D).biUnion (first f h D) := by
    ext x
    rw [changed,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨a,p⟩
      let i := Nat.find p
      obtain ⟨l,m⟩ := Nat.find_spec p
      have w : run x i ∈ (range D).image (run x) := mem_image_of_mem _ l
      refine ⟨run x i,mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,a,w⟩,m⟩,
        mem_filter.mpr ⟨a,i,l,rfl,fun j hj => ?_⟩⟩
      have r : j < i := mem_range.mp hj
      have s : i < D := mem_range.mp l
      exact of_not_not (fun n => Nat.find_min p r ⟨mem_range.mpr (r.trans s),n⟩)
    rintro ⟨z,r,m⟩
    obtain ⟨a,i,t,rfl,_⟩ := mem_filter.mp m
    exact ⟨a,i,t,(mem_filter.mp r).2⟩
  rw [e,card_biUnion]
  intro z hz w hw d
  apply disjoint_left.mpr
  intro x p q
  obtain ⟨_,i,_,rfl,c⟩ := mem_filter.mp p
  obtain ⟨_,j,_,rfl,b⟩ := mem_filter.mp q
  rcases lt_trichotomy i j with l|l|l
  · exact (mem_filter.mp hz).2 (b i (mem_range.mpr l))
  · exact d (congrArg (run x) l)
  exact (mem_filter.mp hw).2 (c j (mem_range.mpr l))

#print axioms mem
#print axioms bound
#print axioms weighted
#print axioms exact
end FloorGradient
