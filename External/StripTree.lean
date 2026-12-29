-- Lean 4.30.0-rc2. Requires TreeLate and GuardBloomRich.
import StripParents
import GuardBloomRich
namespace StripTree
open Classical StripInterval StripScale GuardBloomBands GuardBloomRich StripParents
open GateTest Clock24 CrossScale Filter
noncomputable section

def Clear (h i g r : ℕ) (T : Finset ℕ) :=
  let n := size h g
  (∀ t∈T, t<2^n ∧ r+2^i*t<2^(h+1) ∧ r+2^i*t∉marks h) ∧ n≤h/8 ∧ i+n≤h

theorem reduces {h i g r t u m j : ℕ} {T : Finset ℕ}
    (q : Clear h i g r T) (b : t∈T) (c : u∈T)
    (v : m≤StripParents.cut h (size h g)) (w : j≤StripParents.cut h (size h g)) :
    (∃ a d, 0<a ∧ 0<d ∧ run (r+2^i*t+2^(h+1)*a) m=run (r+2^i*u+1+2^(h+1)*d) j) ↔
      run (r+2^i*t) m=run (r+2^i*u+1) j := by
  obtain ⟨f,p,s⟩ := q
  obtain ⟨t0,t1,t2⟩ := f t b
  obtain ⟨u0,u1,u2⟩ := f u c
  constructor
  · rintro ⟨a,d,_,_,e⟩
    by_contra l
    exact StripParents.avoid p s t0 u0 t1 u1 t2 u2 v w l e
  intro e
  let a := 3^odds (r+2^i*u+1) j * 2^(h+1-j)
  let d := 3^odds (r+2^i*t) m * 2^(h+1-m)
  have y : StripParents.cut h (size h g)≤h := by unfold StripParents.cut;omega
  refine ⟨a,d,by unfold a;positivity,by unfold d;positivity,?_⟩
  rw [StripLiftRisk.slope _ _ (by omega : m≤h+1),StripLiftRisk.slope _ _ (by omega : j≤h+1),e]
  unfold a d;ring

theorem unlimited {h i g r t u m j a d : ℕ} {T : Finset ℕ}
    (q : Clear h i g r T) (b : t∈T) (c : u∈T)
    (v : m≤StripParents.cut h (size h g)) (w : j≤StripParents.cut h (size h g))
    (e : run (r+2^i*t) m ≠ run (r+2^i*u+1) j) :
    run (r+2^i*t+2^(h+1)*a) m ≠ run (r+2^i*u+1+2^(h+1)*d) j := by
  obtain ⟨f,p,s⟩ := q
  obtain ⟨t0,t1,t2⟩ := f t b
  obtain ⟨u0,u1,u2⟩ := f u c
  exact StripParents.avoid p s t0 u0 t1 u1 t2 u2 v w e

theorem select {h : ℕ} (p : 6144≤h.log2) (l : 1024≤h) {S : Finset ℕ}
    (s : S⊆SafeSources.pool h) (b : 2^(h+1)<(h+1)^2*S.card) :
    ∃ i g r x X T, Frame h i g r x X ∧ StripLate.Large h i g x X T ∧
      (∀ t∈T, r+2^i*t∈S) ∧ Clear h i g r T := by
  let A := S \ marks h
  have z : A⊆S := Finset.sdiff_subset
  have c : S.card≤A.card+(marks h).card := (Finset.card_le_card
    (show S⊆A∪marks h by
      intro x e
      by_cases k : x∈marks h
      · exact Finset.mem_union_right _ k
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨e,k⟩))).trans (Finset.card_union_le _ _)
  have d : 2^h<(h+1)^2*A.card := by
    have y := b.trans_le (Nat.mul_le_mul_left _ c)
    rw [pow_succ,mul_add,mul_comm _ (marks h).card] at y
    have := paidAt l;omega
  obtain ⟨i,g,r,x,X,f,v⟩ := TreeSlab.select p A (z.trans s) d
  obtain ⟨T,m,q⟩ := TreeCut.retain p f _ (Finset.filter_subset _ _) v
  have inc (t) (a : t∈T) : r+2^i*t∈A := (Finset.mem_filter.mp (m a)).2
  refine ⟨i,g,r,x,X,T,f,q,fun t a => z (inc t a),?_⟩
  obtain ⟨_,_,e,_,_,_,k,w,_⟩ := f
  refine ⟨?_,k,by omega⟩
  intro t a
  have u := Finset.mem_range.mp (Finset.mem_filter.mp (m a)).1
  exact ⟨u,by rw [pow_succ'];exact (e t u).2,(Finset.mem_sdiff.mp (inc t a)).2⟩

set_option exponentiation.threshold 6400 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∃ i g r x X T, Frame h i g r x X ∧ StripLate.Large h i g x X T ∧
        (∀ t∈T, r+2^i*t∈roots k h) ∧ Clear h i g r T := by
  filter_upwards [surplus bad,eventually_ge_atTop (2^6144)] with k a l
  obtain ⟨h,p,b,m⟩ := twice a
  have z := (l.trans (grow.id_le k)).trans p
  refine ⟨h,p,b,select ?_ (by omega) ?_ m⟩
  · exact (Nat.le_log2 (by have := (Nat.two_pow_pos 6144).trans_le z;omega : h≠0)).mpr z
  exact fun _ e => (Finset.mem_filter.mp (GuardBloomGrid.inside e).2).1

#print axioms reduces
#print axioms unlimited
#print axioms select
#print axioms forced
end
end StripTree
