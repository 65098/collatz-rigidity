-- Lean 4.30.0-rc2. Rich descendant groups inside the same finite cutoff tree.
import IslandPortTrim
namespace IslandPortDeadline
open GuardSourceGrid GuardBloomRate GuardBloomCost GuardBloomWindow
open GuardSourceTower GateTest Classical
open IslandPortGrove (nextSet)
open IslandPortTrim (bill)
noncomputable section

def forest (H w Q : ℕ) : ℕ → ℕ → Finset ℕ
  | 0 => rows (clip H) (level H) (level H+1)
  | d+1 => nextSet (forest H w Q d) w Q
theorem base (H w Q d h : ℕ) : forest H w Q d h ⊆ rows (clip H) (level H) (level H+1) h := by
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih => exact (Finset.filter_subset _ _).trans ih
theorem inside {H w Q d h x : ℕ} (p : x∈forest H w Q d h) :
    h<H ∧ x∈DepthPool.pool h := GuardBloomGrid.inside (base H w Q d h p)
theorem fee (H w Q d : ℕ) :
    M H ≤ total (forest H w Q d) H + cost (level H) (level H+1) + d*bill w Q := by
  induction d with
  | zero =>
    have e : M H=total (clip H) H := by
      unfold M total
      apply Finset.sum_congr rfl
      intro h p
      simp [mass,clip,Finset.mem_range.mp p]
    rw [e,Nat.cast_zero,zero_mul,add_zero]
    exact GuardBloomCost.trim (fun h => (GuardBloomWindow.sub H h).trans (fitsPool h)) _ _ H
  | succ d ih =>
    have t := IslandPortTrim.trim (S:=forest H w Q d) (fun h _ e => fitsPool h (inside e).2) w Q H
    rw [forest,Nat.cast_succ];linarith

theorem select {N H w Q d : ℕ} (l : M N+reserve+cost (level H) (level H+1)+d*bill w Q<M H) :
    ∃ h, N≤h ∧ h<H ∧ 2^h<(h+1)^2*(forest H w Q d h).card := by
  by_contra! b
  let S := forest H w Q d
  have t : total S H≤M N+reserve := by
    let g := fun h => if h<N then mass DepthPool.pool h else 0
    have f (h) (p : h∈Finset.range H) : mass S h ≤ g h + rent h := by
      by_cases q : h<N
      · apply le_add_of_le_of_nonneg _ (by unfold rent;positivity)
        unfold g;rw [if_pos q];unfold mass
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
          (show S h ⊆ DepthPool.pool h from fun _ z => (inside z).2))) (by positivity)
      unfold g;rw [if_neg q,zero_add]
      unfold mass rent S
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast (b h (by omega) (Finset.mem_range.mp p)).trans
        (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ h))
    apply (Finset.sum_le_sum f).trans
    rw [Finset.sum_add_distrib]
    apply add_le_add _ (rents.sum_le_tsum _ (fun _ _ => by unfold rent;positivity))
    unfold g
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun h m => Finset.mem_range.mpr (Finset.mem_filter.mp m).2)
      (fun _ _ _ => by unfold mass;positivity)
  have a := fee H w Q d
  unfold S at t
  linarith

theorem window (bad : ∃ x, 0<x ∧ ¬Converges x) (N w Q d : ℕ) :
    ∃ h H, N≤h ∧ h<H ∧ M H≤2*(M h+reserve+1+d*bill w Q)+1 ∧
      2^h<(h+1)^2*(forest H w Q d h).card := by
  let C := 2*(M N+reserve+1+d*bill w Q)
  have e := GuardBloomRate.large bad C
  let H := Nat.find e
  have g : C<M H := Nat.find_spec e
  have l : M N+reserve+cost (level H) (level H+1)+d*bill w Q<M H := by
    unfold C at g;linarith [GuardBloomRate.upper H]
  obtain ⟨h,a,b,v⟩ := select l
  refine ⟨h,H,a,b,?_,v⟩
  have q : M (H-1)≤C := not_lt.mp (Nat.find_min e (show H-1<H by omega))
  have m := GuardBloomRate.step (H-1)
  rw [Nat.sub_add_cancel (by omega)] at m
  unfold C at q
  linarith [GuardBloomWindow.mono a]

def Group (H w Q d h x r j : ℕ) (A : Finset ℕ) :=
  h+w+Q<j ∧ j<H ∧ 2^(j-(h+w)) < A.card*(j-(h+w)+1)^2 ∧
  ∀ y∈A, y∈forest H w Q d j ∧ y%2^(h+1+w)=x+2^(h+1)*r ∧
    Inherits h x y ∧ OrbitWindows.Boundary y

theorem branch {H w Q d h x r : ℕ} (t : x∈forest H w Q (d+1) h) (l : r<2^w) :
    ∃ j A, Group H w Q d h x r j A := by
  obtain ⟨j,b,e⟩ := (Finset.mem_filter.mp t).2 r l
  let A := IslandPortReturn.fiber (forest H w Q d) (h+w) (x+2^(h+1)*r) j
  have size : 2^(j-(h+w)) < A.card*(j-(h+w)+1)^2 := by
    change (2:ℝ)^(j-(h+w))*IslandPortGrove.rent (j-(h+w)) < A.card at e
    unfold IslandPortGrove.rent at e
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)] at e
    exact_mod_cast e
  have ne : A.Nonempty := by
    by_contra v
    rw [Finset.not_nonempty_iff_eq_empty.mp v] at size
    simp at size
  obtain ⟨z,v⟩ := ne
  refine ⟨j,A,b,(inside (Finset.mem_filter.mp v).1).1,size,?_⟩
  intro y v
  obtain ⟨m,p⟩ := Finset.mem_filter.mp v
  rw [show h+w+1=h+1+w by omega] at p
  have g := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (inside m).2).1).1).2
  refine ⟨m,p,?_,g.1.1.2⟩
  have a : x+2^(h+1)*(r+2^w*(y/2^(h+1+w)))=y := by
    rw [mul_add,← add_assoc,← mul_assoc,← pow_add,← p,Nat.mod_add_div]
  exact a ▸ inheritAll h x (r+2^w*(y/2^(h+1+w)))
#print axioms branch
#print axioms window
end
end IslandPortDeadline
