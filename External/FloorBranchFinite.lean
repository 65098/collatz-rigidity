import FloorBranchSum

/-! The predecessor on a finite injective segment need not agree with the
periodic predecessor at the entry to a cycle. At most one index is exceptional. -/
namespace FloorBranchFinite
open Finset Filter Q1Retention FloorAtomTail FloorBranchSum
variable {a i l j b x C : ℕ} {I : Finset ℕ}

def safe (a i : ℕ) : Prop :=
  ∀ k>i, S^[k] a = S^[i] a → S^[k-1] a = S^[i-1] a

theorem after (h : ¬safe a i) (t : i<l) : safe a l := by
  unfold safe at h
  push Not at h
  obtain ⟨m,v,r,_⟩ := h
  have rep (n : ℕ) (u : i≤n) : S^[m-i+n] a=S^[n] a := by
    rw [show m-i+n=n-i+m by omega,Function.iterate_add_apply,r,←Function.iterate_add_apply,
      Nat.sub_add_cancel u]
  intro k w e
  rw [←rep (k-1) (by omega),←rep (l-1) (by omega),
    show m-i+(k-1)=m-i-1+k by omega,show m-i+(l-1)=m-i-1+l by omega,
    Function.iterate_add_apply,Function.iterate_add_apply _ _ l,e]

theorem unique (g : Set.InjOn (fun i => S^[i] a) ↑(Icc 1 j))
    (hi : i∈Icc 1 j) (hl : l∈Icc 1 j) (si : safe a i) (sl : safe a l)
    (p : branch a i x) (q : branch a l x) : i=l := by
  have aux {m n i l : ℕ} (hi : i∈Icc 1 j) (hl : l∈Icc 1 j) (sl : safe a l)
      (e : S^[m+1] x=S^[i] a) (f : S^[n+1] x=S^[l] a)
      (u : S^[n] x ≠ S^[l-1] a) (t : m≤n) : i=l := by
    have d : S^[n-m+i] a = S^[l] a := by
      rw [Function.iterate_add_apply,←e,←Function.iterate_add_apply,show n-m+(m+1)=n+1 by omega,f]
    by_cases h : m=n
    · have r := g (mem_Icc.mpr (by simp only [mem_Icc] at hi hl; omega : 1≤n-m+i ∧ n-m+i≤j)) hl d
      omega
    apply False.elim
    apply u
    have w : S^[n] x=S^[n-m+i-1] a := by
      rw [show n-m+i-1=n-(m+1)+i by omega,Function.iterate_add_apply,←e,
        ←Function.iterate_add_apply,Nat.sub_add_cancel (by omega : m+1≤n)]
    apply w.trans
    rcases lt_or_ge l (n-m+i) with r|r
    · exact sl _ r d
    have v := g (mem_Icc.mpr (by simp only [mem_Icc] at hi hl; omega : 1≤n-m+i ∧ n-m+i≤j)) hl d
    rw [v]
  obtain ⟨m,e,u⟩ := p
  obtain ⟨n,f,v⟩ := q
  rcases le_total m n with h|h
  · exact aux hi hl sl e f v h
  exact (aux hl hi si f e u h).symm

theorem combine (c : 0<C) (g : ∀ i ∈ I, ∀ l ∈ I, ∀ x, branch a i x → branch a l x → i=l)
    (p : ∀ i ∈ I, minimum (S^[i] a)=b)
    (w : ∀ i ∈ I, ∀ᶠ n in atTop, pool C a i n) :
    (∑ i ∈ I, 1/(S^[i] a:ℝ)) ≤ ((704*C:ℕ):ℝ)*EventualMinimum.mass b := by
  classical
  have v : ∀ᶠ n in atTop, ∀ i ∈ I, pool C a i n := by
    rw [eventually_all_finset]
    exact w
  have d : (∑ i ∈ I, 1/(S^[i] a:ℝ))/(8*(C:ℝ)) ≤ 88*EventualMinimum.mass b := by
    apply FloorGoodLimit.bound
    filter_upwards [v] with n h
    unfold pool at h
    choose! A m t using h
    have dis : Set.PairwiseDisjoint (↑I : Set ℕ) A := by
      intro i hi l hl ne
      exact disjoint_left.mpr fun x hx hy =>
        ne (g i hi l hl x (m i hi x hx).2.2.1 (m l hl x hy).2.2.1)
    refine ⟨I.biUnion A, ?_, ?_⟩
    · intro x hx
      obtain ⟨i,hi,q⟩ := mem_biUnion.mp hx
      obtain ⟨o,l,_,e⟩ := m i hi x q
      exact ⟨by omega,l,e.trans (p i hi)⟩
    rw [sum_biUnion dis,sum_div,mul_sum]
    apply sum_le_sum
    intro i hi
    apply le_trans _ (t i hi)
    exact le_of_eq (by rw [div_mul_eq_div_div];ring)
  rw [div_le_iff₀ (by positivity)] at d
  apply d.trans_eq
  push_cast
  ring

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {a j b : ℕ} {I : Finset ℕ},
    I ⊆ Icc 1 j → Set.InjOn (fun i => S^[i] a) ↑(Icc 1 j) →
    (∀ i ∈ I, S^[i] a%2=1 ∧ S^[i] a%3≠0 ∧ minimum (S^[i] a)=b) →
    (∑ i ∈ I, 1/(S^[i] a:ℝ)) ≤ (C:ℝ)*EventualMinimum.mass b := by
  classical
  obtain ⟨C,c,f⟩ := FloorBranchForest.forest
  refine ⟨2*(704*C),by positivity,?_⟩
  intro a j b I s g p
  have w (i) (hi : i∈I) : ∀ᶠ n in atTop, pool C a i n := by
    filter_upwards [f (S^[i] a) (S^[i-1] a) (p i hi).1 (p i hi).2.1] with n h
    obtain ⟨A,u,q⟩ := h
    refine ⟨A,?_,q⟩
    intro x hx
    obtain ⟨o,l,⟨k,e,v,_⟩,r⟩ := u x hx
    exact ⟨o,l,⟨k,e,v⟩,r⟩
  rw [←sum_filter_add_sum_filter_not I (safe a), Nat.cast_mul,Nat.cast_ofNat,mul_assoc,two_mul]
  apply add_le_add
  · apply FloorBranchFinite.combine (a:=a) c _ (fun i hi => (p i (mem_filter.mp hi).1).2.2)
      (fun i hi => w i (mem_filter.mp hi).1)
    intro i hi l hl x
    obtain ⟨u,v⟩ := mem_filter.mp hi
    obtain ⟨r,t⟩ := mem_filter.mp hl
    exact FloorBranchFinite.unique g (s u) (s r) v t
  apply FloorBranchFinite.combine (a:=a) c _ (fun i hi => (p i (mem_filter.mp hi).1).2.2)
    (fun i hi => w i (mem_filter.mp hi).1)
  intro i hi l hl _ _ _
  have m := (mem_filter.mp hi).2
  have n := (mem_filter.mp hl).2
  rcases lt_trichotomy i l with h|h|h
  · exact False.elim (n (after m h))
  · exact h
  exact False.elim (m (after n h))

#print axioms after
#print axioms unique
#print axioms bound
end FloorBranchFinite
