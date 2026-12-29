-- Lean 4.30.0-rc2. The cross-arm collision graph is empty on a dense local test set.
import StripRange
namespace StripInterval
open Classical StripCross IslandRestart StripExtensions StripPrice Clock24 CrossScale
open StripJoint StripScale StripMany StripManyMass StripNoise
noncomputable section

def good (n i x X : ℕ) := Finset.range (2^n) \ (deviations n i x ∪ deviations n i X)

theorem normal {n i x X t : ℕ} (a : t∈good n i x X) :
    t<2^n ∧ Normal n i (x+2^i*t) ∧ Normal n i (X+2^i*t) := by
  obtain ⟨h,r⟩ := Finset.mem_sdiff.mp a
  exact ⟨Finset.mem_range.mp h,
    fun u => r (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,u⟩)),
    fun u => r (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,u⟩))⟩

theorem weight (n i x X : ℕ) :
    1-4/((n:ℝ)+1)^6 ≤ ((good n i x X).card:ℝ)/2^n := by
  have incl : Finset.range (2^n) ⊆ good n i x X ∪ (deviations n i x ∪ deviations n i X) := by
    intro t a
    by_cases h : t∈deviations n i x ∪ deviations n i X
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨a,h⟩)
  have h := (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_range] at h
  have hr : (2:ℝ)^n ≤ ((good n i x X).card:ℝ)+
      (((deviations n i x).card:ℝ)+(deviations n i X).card) := by exact_mod_cast h
  rw [le_div_iff₀ (by positivity),sub_mul,one_mul,div_mul_eq_mul_div,
      sub_le_comm,le_div_iff₀ (by positivity)]
  have u := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hr) (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)^6)
  exact u.trans (by rw [add_mul];linarith only [StripManyMass.scarce n i x,StripManyMass.scarce n i X])

/-- Finite geometry only. There is no hypothesis about convergence or keep. -/
def Frame (h i g r x X : ℕ) :=
  let n := size h g
  ((x=r ∧ X=r+1) ∨ (x=r+1 ∧ X=r)) ∧ Start (h/8) i g x X ∧
  (∀ t<2^n, 2^h≤r+2^i*t ∧ r+2^i*t<2*2^h) ∧
  32*radius n≤g ∧ 6*(n/24)+17*g≤n ∧ 0< i ∧ n≤h/8 ∧
  i+n+1+h/8<h ∧ (i+h/8)*2^(h/8+h/8+1)+1<2^i

theorem finite {h i g r x X : ℕ} (p : 6144≤h.log2) (q : Joint h i g r x X) :
    Frame h i g r x X := by
  have b := StripRange.bounds p q
  obtain ⟨_,_,_,_,o,s,t,z,w,_⟩ := q
  exact ⟨o,s,t,z,w,b⟩

theorem localEmpty {h i g r x X t u m n : ℕ} (c0 : Frame h i g r x X)
    (a : t∈good (size h g) i x X) (b : u<2^(size h g))
    (j0 : m≤ i+size h g) (J0 : n≤ i+size h g) (s : n≤m+h/8) (S : m≤n+h/8) :
    run (x+2^i*t) m ≠ run (X+2^i*u) n := by
  let N := size h g
  let D := h/8
  obtain ⟨o,q,sh,sz,_,w,sm,k,z⟩ := c0
  obtain ⟨A,lt,rt⟩ := normal a
  have v : x+1=X ∨ X+1=x := by omega
  have l : 2^h≤x+2^i*t := by have := (sh t A).1;omega
  have r : 2^h≤X+2^i*u := by have := (sh u b).1;omega
  have j : m≤ i+h/8 := by omega
  have J : n≤ i+h/8 := by omega
  let R := (i+h/8)*2^(h/8+h/8+1)
  let B := 2^(i+N+1)
  have U : 2^(h/8)*B<2^h := by
    unfold B N;rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  change R+1<2^i at z
  have H : X+2^i*u+R≤x+2^i*t+B ∧ x+2^i*t+R≤X+2^i*u+B := by
    have g1 := Nat.mul_le_mul_left (2^i) (show t+1≤2^(N) from
      A)
    have g2 := Nat.mul_le_mul_left (2^i) (show u+1≤2^(N) from b)
    rw [Nat.mul_succ,← pow_add] at g1 g2
    unfold B;rw [pow_succ 2 (i+N)];omega
  intro e
  have f := lifts q t
  have c := f.1.2
  have d : ∀ j< i, ¬Hit D (X+2^i*u) j := fun j h => (lifts q u).2.1 j h.le
  have y : m=n ∧ odds (x+2^i*t) m=odds (X+2^i*u) n ∧
      X+2^i*u≤x+2^i*t+R ∧ x+2^i*t≤X+2^i*u+R := by
    rcases le_total m n with o|o
    · exact collision w c d o J s le_rfl H.1 H.2 (U.trans_le l) (U.trans_le r) e
    obtain ⟨i1,i2,i3,i4⟩ := collision w d c o j S le_rfl H.2 H.1 (U.trans_le r) (U.trans_le l) e.symm
    exact ⟨i1.symm,i2.symm,i4,i3⟩
  obtain ⟨rfl,oi,lo,hi⟩ := y
  have eq : t=u := by
    have z' : R+1<2^i := z
    rcases lt_trichotomy t u with g1|g1|g1
    · have h1 := Nat.mul_le_mul_left (2^i) (show t+1≤u from g1)
      rw [Nat.mul_succ] at h1;omega
    · exact g1
    have h2 := Nat.mul_le_mul_left (2^i) (show u+1≤t from g1)
    rw [Nat.mul_succ] at h2;omega
  subst u
  have diff (d : ℕ) (h1 : d≤N) : odds (x+2^i*t) (i+d)<odds (X+2^i*t) (i+d) := by
    have v1 := balance lt h1
    have v2 := balance rt h1
    have v3 := f.2.2
    have v4 : 0<radius (size h g) := by unfold radius;positivity
    unfold N at *;omega
  by_cases a0 : i≤m
  · have j1 := diff (m-i) (by unfold N;omega)
    rw [Nat.add_sub_of_le a0] at j1;omega
  have j1 := nested e (i-m)
  rw [Nat.add_sub_of_le (by omega : m≤ i)] at j1
  have e1 := (collision w c d (le_refl i) (by omega) (by omega) le_rfl H.1 H.2
    (U.trans_le l) (U.trans_le r) j1).2.1
  exact (diff 0 (Nat.zero_le _)).ne e1

theorem empty {h i g r x X t u m n : ℕ} (p : 6144≤h.log2) (c0 : Joint h i g r x X)
    (a : t∈good (size h g) i x X) (b : u<2^(size h g))
    (j0 : m≤ i+size h g) (J0 : n≤ i+size h g) (s : n≤m+h/8) (S : m≤n+h/8) :
    run (x+2^i*t) m ≠ run (X+2^i*u) n :=
  localEmpty (finite p c0) a b j0 J0 s S

theorem suite {h i g r x X t : ℕ} (q : Frame h i g r x X)
    (a : t∈good (size h g) i x X) :
    Suite (h/8) i g (size h g) (size h g/24) (x+2^i*t) (X+2^i*t) := by
  obtain ⟨_,s,_,z,w,_⟩ := q
  exact many (lifts s t) z w (normal a).2.1 (normal a).2.2

theorem allDepths {h i g r x X t : ℕ} (q : Joint h i g r x X)
    (a : t∈good (size h g) i x X) :
    Suite (h/8) i g (size h g) (size h g/24) (x+2^i*t) (X+2^i*t) := by
  obtain ⟨_,_,_,_,_,s,_,z,w,_⟩ := q
  exact many (lifts s t) z w (normal a).2.1 (normal a).2.2
#print axioms weight
#print axioms finite
#print axioms localEmpty
#print axioms suite
#print axioms empty
#print axioms allDepths
end
end StripInterval
