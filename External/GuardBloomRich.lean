-- Lean 4.30.0-rc2. Use the factor two between pool mass and grid threshold.
import GuardBloomBands
import GuardBloomGrid
import TreeLate
namespace GuardBloomRich
open GuardBloomWindow GuardBloomCost GuardBloomBands GuardSourceTower GuardSourceGrid
open Filter GateTest DepthPool Classical
noncomputable section
theorem twice {N H w d : ℕ} (l : M N+reserve+cost w d<M H) :
    ∃ h, N≤h ∧ h<H ∧ 2^(h+1)<(h+1)^2*(rows (clip H) w d h).card := by
  by_contra! b
  let S := rows (clip H) w d
  have s : M H≤total S H+cost w d := by
    have e : M H=total (clip H) H := by
      unfold M total
      apply Finset.sum_congr rfl
      intro h p
      simp [mass,clip,Finset.mem_range.mp p]
    rw [e]
    exact trim (fun h => (GuardBloomWindow.sub H h).trans (fitsPool h)) w d H
  have t : total S H≤M N+reserve := by
    let g := fun h => if h<N then mass pool h else 0
    have f (h) (p : h∈Finset.range H) : mass S h ≤ g h + rent h := by
      by_cases q : h<N
      · apply le_add_of_le_of_nonneg _ (by unfold rent;positivity)
        unfold g;rw [if_pos q];unfold mass
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
          ((GuardSourceGrid.sub _ _ _ _).trans (GuardBloomWindow.sub H h)))) (by positivity)
      unfold g;rw [if_neg q,zero_add]
      unfold mass rent S
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast b h (by omega) (Finset.mem_range.mp p)
    apply (Finset.sum_le_sum f).trans
    rw [Finset.sum_add_distrib]
    apply add_le_add _ (rents.sum_le_tsum _ (fun _ _ => by unfold rent;positivity))
    unfold g
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun h m => Finset.mem_range.mpr (Finset.mem_filter.mp m).2)
      (fun _ _ _ => by unfold mass;positivity)
  exact l.not_ge (s.trans (add_le_add_left t _))

def Actor (h : ℕ) (A : Finset ℕ) (y : ℕ) :=
  ∃ i g r x X T, StripInterval.Frame h i g r x X ∧ StripLate.Large h i g x X T ∧
    (∀ t∈T, r+2^i*t∈A) ∧ ∃ t∈T, y=r+2^i*t

theorem actors {h : ℕ} (p : 6144≤h.log2) {A : Finset ℕ} (s : A⊆SafeSources.pool h)
    (b : 2^(h+1)<(h+1)^2*A.card) :
    2^h<(h+1)^2*(A.filter (Actor h A)).card := by
  let R := A.filter fun y => ¬Actor h A y
  by_contra! l
  have v : 2^h<(h+1)^2*R.card := by
    have c : (A.filter (Actor h A)).card+R.card=A.card :=
      Finset.card_filter_add_card_filter_not _
    rw [pow_succ,← c,mul_add] at b;omega
  obtain ⟨i,g,r,x,X,f,z⟩ := TreeSlab.select p R ((Finset.filter_subset _ _).trans s) v
  obtain ⟨T,u,q⟩ := TreeCut.retain p f _ (Finset.filter_subset _ _) z
  have m : T.Nonempty := by
    by_contra! e
    have a := q.2
    simp [e] at a
  obtain ⟨j,t⟩ := m
  have inR (a) (e : a∈T) : r+2^i*a∈R := (Finset.mem_filter.mp (u e)).2
  apply (Finset.mem_filter.mp (inR j t)).2
  exact ⟨i,g,r,x,X,T,f,q,fun a e => (Finset.mem_filter.mp (inR a e)).1,j,t,rfl⟩

def roots (k h : ℕ) := rows (clip (edge (k+1))) k (k+1) h

set_option exponentiation.threshold 6400 in
theorem every (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧ GuardBloomBands.width h=k ∧
      2^6144≤h ∧ 2^h<(h+1)^2*((roots k h).filter (Actor h (roots k h))).card := by
  filter_upwards [surplus bad,eventually_ge_atTop (2^6144)] with k a l
  obtain ⟨h,p,b,m⟩ := twice a
  have z := (l.trans (grow.id_le k)).trans p
  refine ⟨h,p,b,atBand p b,z,actors ?_ ?_ m⟩
  · exact (Nat.le_log2 (by have := (Nat.two_pow_pos 6144).trans_le z;omega : h≠0)).mpr z
  exact fun _ e => (Finset.mem_filter.mp (GuardBloomGrid.inside e).2).1
#print axioms twice
#print axioms actors
#print axioms every
end
end GuardBloomRich
