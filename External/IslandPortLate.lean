-- Lean 4.30.0-rc2. Strengthen TreeLate with nested high-cardinality groups.
import IslandPortFresh

namespace IslandPortLate
open IslandPortDeadline Classical
open GuardBloomWindow GuardBloomRate GuardSourceGrid StripInterval StripScale
open Filter GateTest Clock24 CrossScale

set_option exponentiation.threshold 6400 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (w Q d : ℕ) :
    ∃ᶠ h : ℕ in atTop, ∃ H, h<H ∧ M H≤2*(M h+reserve+1+(d+1:ℕ)*IslandPortTrim.bill w Q)+1 ∧
      ∃ i g r x X T, Frame h i g r x X ∧ StripLate.Large h i g x X T ∧
      (∀ t∈T, r+2^i*t∈rows (clip H) (level H) (level H+1) h) ∧
      (∀ t∈T, ∀ a<2^w, ∃ j A, Group H w Q d h (r+2^i*t) a j A ∧
        ∀ side, 2^(j-(h+w)) <
          (A.image (fun y => IslandPortFresh.trace h w j y side)).card*(j-(h+w)+1)^2) ∧
      (∀ t∈T, ∀ u∈T, ∀ m k, run (r+2^i*t) m ≠ run (r+2^i*u+1) k) := by
  classical
  apply frequently_atTop.2
  intro N
  obtain ⟨h,H,l,b,c,v⟩ := IslandPortDeadline.window bad (max N (2^6144)) w Q (d+1)
  obtain ⟨a,z⟩ := max_le_iff.mp l
  have hp : 6144≤h.log2 := (Nat.le_log2 (by
    have := (Nat.two_pow_pos 6144).trans_le z
    omega : h≠0)).mpr z
  let S := forest H w Q (d+1) h
  have sub : S⊆SafeSources.pool h := fun _ e =>
    (Finset.mem_filter.mp (IslandPortDeadline.inside e).2).1
  obtain ⟨i,g,r,x,X,f,p⟩ := TreeSlab.select hp S sub v
  obtain ⟨T,u,q⟩ := TreeCut.retain hp f _ (Finset.filter_subset _ _) p
  have s : ∀ t∈T, r+2^i*t∈S := fun _ e => (Finset.mem_filter.mp (u e)).2
  refine ⟨h,a,H,b,c,i,g,r,x,X,T,f,q,fun t e => base H w Q (d+1) h (s t e),?_,?_⟩
  · intro t e a m
    obtain ⟨j,A,b⟩ := IslandPortDeadline.branch (s t e) m
    exact ⟨j,A,b,IslandPortFresh.volume b⟩
  have color (t) (e : t∈T) : Converges (r+2^i*t) ∧ ¬Converges (r+2^i*t+1) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (sub (s t e))).1).2.1.1.2
  intro t e j d m k
  apply StripIntercept.never
  exact fun eq => (color j d).2 (eq.mp (color t e).1)

#print axioms forced
end IslandPortLate
