import FloorBranchForest
import FloorGoodLimit

/-! Side branches entering an injective odd orbit at distinct indices
are disjoint once the immediate predecessor on that orbit is excluded. -/
namespace FloorBranchSum
open Finset Filter Q1Retention FloorAtomTail
variable {a j b x C : ℕ} {I : Finset ℕ}

def branch (a i x : ℕ) :=
  ∃ k, S^[k+1] x=S^[i] a ∧ S^[k] x ≠ S^[i-1] a

theorem unique (g : Function.Injective (fun i => S^[i] a)) {i l : ℕ}
    (p : branch a i x) (q : branch a l x) : i=l := by
  have aux {m n i l : ℕ} (e : S^[m+1] x=S^[i] a) (f : S^[n+1] x=S^[l] a)
      (u : S^[n] x ≠ S^[l-1] a) (t : m≤n) : i=l := by
    have d : S^[n-m+i] a = S^[l] a := by
      rw [Function.iterate_add_apply,←e,←Function.iterate_add_apply,show n-m+(m+1)=n+1 by omega,f]
    have r := g d
    by_cases h : m=n
    · omega
    apply False.elim
    apply u
    rw [show l-1=n-(m+1)+i by omega,Function.iterate_add_apply,←e,
      ←Function.iterate_add_apply,Nat.sub_add_cancel (by omega : m+1≤n)]
  obtain ⟨m,e,u⟩ := p
  obtain ⟨n,f,v⟩ := q
  rcases le_total m n with h|h
  · exact aux e f v h
  exact (aux f e u h).symm

def pool (C a i n : ℕ) : Prop :=
  ∃ A : Finset ℕ, (∀ x ∈ A, x%2=1 ∧ x<2^(11*(8*n+500)) ∧
    branch a i x ∧ minimum x=minimum (S^[i] a)) ∧
    (n:ℝ)/(8*(C:ℝ)*S^[i] a) ≤ ∑ x ∈ A, 1/(x:ℝ)

theorem combine (c : 0<C) (g : Function.Injective (fun i => S^[i] a))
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
        ne (unique g (m i hi x hx).2.2.1 (m l hl x hy).2.2.1)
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
    I ⊆ Icc 1 j → Function.Injective (fun i => S^[i] a) →
    (∀ i ∈ I, S^[i] a%2=1 ∧ S^[i] a%3≠0 ∧ minimum (S^[i] a)=b) →
    (∑ i ∈ I, 1/(S^[i] a:ℝ)) ≤ (C:ℝ)*EventualMinimum.mass b := by
  obtain ⟨C,c,f⟩ := FloorBranchForest.forest
  refine ⟨704*C,by positivity,?_⟩
  intro a j b I _ g p
  apply combine c g (fun i hi => (p i hi).2.2)
  intro i hi
  filter_upwards [f (S^[i] a) (S^[i-1] a) (p i hi).1 (p i hi).2.1] with n h
  obtain ⟨A,u,q⟩ := h
  refine ⟨A,?_,q⟩
  intro x hx
  obtain ⟨o,l,⟨k,e,v,_⟩,w⟩ := u x hx
  exact ⟨o,l,⟨k,e,v⟩,w⟩

#print axioms unique
#print axioms bound
end FloorBranchSum
