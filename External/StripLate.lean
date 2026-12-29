-- Lean 4.30.0-rc2. All unproved collision work is outside a concrete rectangle.
import StripInterval
namespace StripLate
open StripInterval StripSlab StripScale StripJoint GateTest Clock24 CrossScale Filter Classical
noncomputable section

theorem portion {h i g r x X : ℕ} (p : 6144≤h.log2) (q : Joint h i g r x X) :
    let n := size h g
    2^n<8*(h+1)^2*((both h i g n (n/24) r x X) ∩ good n i x X).card := by
  let n := size h g
  let M := both h i g n (n/24) r x X
  let R := good n i x X
  let U := M ∩ R
  have l : 2^n<4*(h+1)^2*M.card := q.2.2.2.2.2.2.2.2.2
  have b : 32*(h+1)^2≤(n+1)^6 := by
    have y : h+1≤2^(h.log2+1) := Nat.lt_log2_self (n:=h)
    apply (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left y 2)).trans
    apply le_trans _ (Nat.pow_le_pow_left (show 2^(3*h.log2/8)≤n+1 by
      unfold n size base;omega) 6)
    change 2^5*(2^(h.log2+1))^2 ≤ (2^(3*h.log2/8))^6
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have w : M ∪ R ⊆ Finset.range (2^n) := by
    apply Finset.union_subset
    · exact Finset.inter_subset_left.trans (Finset.filter_subset _ _)
    exact Finset.sdiff_subset
  have a : M.card+R.card≤2^n+U.card := by
    rw [← Finset.card_union_add_card_inter]
    exact Nat.add_le_add_right ((Finset.card_le_card w).trans_eq (Finset.card_range _)) _
  have e : (M.card:ℝ)+R.card≤2^n+(U.card:ℝ) := by exact_mod_cast a
  have v : (2:ℝ)^n<4*((h:ℝ)+1)^2*(M.card:ℝ) := by exact_mod_cast l
  have z : (32:ℝ)*((h:ℝ)+1)^2 ≤ ((n:ℝ)+1)^6 := by exact_mod_cast b
  have y := weight n i x X
  have er : 4/((n:ℝ)+1)^6 ≤ 1/(8*((h:ℝ)+1)^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)];linarith
  have t := (le_div_iff₀ (by positivity)).mp ((sub_le_sub_left er (1:ℝ)).trans y)
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul,sub_le_comm,le_div_iff₀ (by positivity)] at t
  have k := mul_le_mul_of_nonneg_left e (by positivity : 0≤8*((h:ℝ)+1)^2)
  change ((2:ℕ)^n<8*(h+1)^2*U.card)
  have f : (2:ℝ)^n<8*((h:ℝ)+1)^2*(U.card:ℝ) := by
    change ((2:ℝ)^n-R.card)*(8*((h:ℝ)+1)^2)≤2^n at t
    linarith only [t,v,k]
  exact_mod_cast f


def Outside (h i n m k : ℕ) :=
  i+n<m ∨ i+n<k ∨ m+h/8<k ∨ k+h/8<m

theorem outside {h i g r x X t u m k : ℕ} (f : Frame h i g r x X)
    (a : t∈good (size h g) i x X) (b : u<2^(size h g))
    (e : run (x+2^i*t) m = run (X+2^i*u) k) :
    Outside h i (size h g) m k := by
  unfold Outside
  by_contra! z
  exact localEmpty f a b z.1 z.2.1 z.2.2.1 z.2.2.2 e

def Large (h i g x X : ℕ) (T : Finset ℕ) :=
  T ⊆ good (size h g) i x X ∧ 2^(size h g) < 8*(h+1)^2*T.card

theorem prevent {h i g r x X : ℕ} (p : 6144≤h.log2) (q : Joint h i g r x X) :
    ∃ T, Large h i g x X T ∧ (∀ t∈T, r+2^i*t∈SafeSources.pool h) ∧
      ∀ t∈T, ∀ u∈T, ∀ m k, run (x+2^i*t) m ≠ run (X+2^i*u) k := by
  let n := size h g
  let U := both h i g n (n/24) r x X ∩ good n i x X
  have m : ∀ t∈U, r+2^i*t∈SafeSources.pool h := fun t a =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp a).1).1).2
  refine ⟨U,⟨Finset.inter_subset_right,portion p q⟩,m,?_⟩
  have c (t) (a : t∈U) : Converges (r+2^i*t) ∧ ¬Converges (r+1+2^i*t) := by
    rw [Nat.add_right_comm]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (m t a)).1).2.1.1.2
  intro t a u b j k
  apply StripIntercept.never
  unfold StripIntercept.Different
  obtain ⟨_,_,_,_,o,_⟩ := q
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fun e => (c u b).2 (e.mp (c t a).1)
  exact fun e => (c t a).2 (e.mpr (c u b).1)

set_option exponentiation.threshold 6400 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ h in atTop, ∃ i g r x X T, Frame h i g r x X ∧ Large h i g x X T ∧
      (∀ t∈T, r+2^i*t∈SafeSources.pool h) ∧
      ∀ t∈T, ∀ u∈T, ∀ m k, run (x+2^i*t) m ≠ run (X+2^i*u) k := by
  refine ((StripJoint.forced bad).and_eventually (eventually_ge_atTop (2^6144))).mono ?_
  rintro h ⟨⟨i,g,r,x,X,q⟩,l⟩
  have p : 6144≤h.log2 := (Nat.le_log2 (by
    have := (Nat.two_pow_pos 6144).trans_le l;omega : h≠0)).mpr l
  obtain ⟨T,v,w⟩ := prevent p q
  exact ⟨i,g,r,x,X,T,StripInterval.finite p q,v,w⟩

theorem sufficient
    (cross : ∀ᶠ h in atTop, ∀ i g r x X T, Frame h i g r x X → Large h i g x X T →
      ∃ t∈T, ∃ u∈T, ∃ m k, Outside h i (size h g) m k ∧
        run (x+2^i*t) m = run (X+2^i*u) k) :
    ∀ x, 0<x → Converges x := by
  intro x hx
  by_contra b
  obtain ⟨h,⟨i,g,r,y,Y,T,f,t,_,e⟩,v⟩ := ((forced ⟨x,hx,b⟩).and_eventually cross).exists
  obtain ⟨j,a,u,c,m,k,_,w⟩ := v i g r y Y T f t
  exact e j a u c m k w
#print axioms portion
#print axioms outside
#print axioms forced
#print axioms sufficient
end
end StripLate
