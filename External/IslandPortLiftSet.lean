-- Lean 4.30.0-rc2. Joint lower bound for finite-resolution trajectories of positive lifts.
import IslandPortLiftPath
import IslandPortClockSet
namespace IslandPortLiftSet
open IslandPortMulti IslandPortLiftPath StripExtensions StripPrice IslandRestart IslandPortShear Classical
noncomputable section

def depth (g L d : ℕ) := g+(d+1)*L

theorem bound {g L n : ℕ} (p : 0<g) (a : 0<L) (b : n*L≤g) (Y : Finset (ℕ → ℝ))
    (v : ∀ t∈passes (2*g) (2*g) g 0 1, 0<t → ∃ z∈Y, ∀ d<n, ∀ j,
      First (depth g L d) (2^(2*g)*t+1) j →
      skew (2^(2*g)*t) (depth g L d) (depth g L d) j ∈ Set.Ico (z d) (z d+1/2^L)) :
    (1-4/Real.exp (g/2048:ℝ)-1/2^(16*g))*2^(n*L) ≤ (Y.card:ℝ)*((18*g+1).choose n:ℝ) := by
  classical
  let P := passes (2*g) (2*g) g 0 1
  let T := P.erase 0
  let f := fun t : ℕ => 2^(2*g)*t
  let S := T.image f
  have c : S.card=T.card := by
    apply Finset.card_image_iff.mpr
    intro u _ w _ e
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e
  have s : S ⊆ Finset.range (2^(2*g+16*g)) := by
    intro y h
    obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp h
    have a := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp m).2).1
    rw [Finset.mem_range,pow_add]
    exact Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _)
  have r (y) (h : y∈S) : y%2^(2*g)=0 := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
    exact Nat.mul_mod_right _ _
  let D := depth g L
  have dl {d : ℕ} (l : d<n) : g+L≤D d ∧ D d≤2*g := by
    have u := Nat.mul_le_mul_right L (show d+1≤n by omega)
    unfold D depth
    rw [Nat.succ_mul] at u ⊢;omega
  have w (y : ℕ) : ∃ z : ℕ → ℝ, y∈S → Full (2*g) (2*g) g y (y+1) ∧
      z∈Y ∧ ∀ d<n, ∀ j, First (D d) (y+1) j →
      skew y (D d) (D d) j ∈ Set.Ico (z d) (z d+1/2^L) := by
    by_cases h : y∈S
    · obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨nz,mem⟩ := Finset.mem_erase.mp m
      obtain ⟨z,u,q⟩ := v t mem (Nat.pos_of_ne_zero nz)
      refine ⟨z,fun _ => ⟨?_,u,q⟩⟩
      simpa only [f, zero_add, add_comm 1] using (Finset.mem_filter.mp mem).2
    exact ⟨0,fun a => (h a).elim⟩
  choose Z hZ using w
  have jt (x d : ℕ) : ∃ j, x∈S → d<n →
      First (D d) x (D d) ∧ First (D d) (x+1) j ∧ D d+g≤j ∧ j≤18*g := by
    by_cases e : x∈S ∧ d<n
    · have u := dl e.2
      obtain ⟨q,j,h⟩ := pair (D:=D d) (hZ x e.1).1 (by omega) u.2
      exact ⟨j,fun _ _ => ⟨q,h⟩⟩
    exact ⟨0,fun t l => (e ⟨t,l⟩).elim⟩
  choose J hJ using jt
  let I := fun (_ : ℕ) => D
  have z := IslandPortClockSet.multi (I:=I) (J:=J) (D:=D) (n:=n) (B:=n) (L:=L) (m:=2*g) a s
    (by
      intro x t d u
      obtain ⟨M,N,q,h⟩ := hJ x d t u
      have := dl u
      refine ⟨M,N,?_,?_⟩ <;> unfold top I <;> omega)
    (by
      intro x t d u e W q
      have m := hJ x d t u
      have k := hJ x e t W
      have R : D d+L≤D e := by
        have := Nat.mul_le_mul_right L (show d+1≤e by omega)
        unfold D depth
        rw [Nat.succ_mul e];omega
      have := space m.2.1 k.2.1 R
      unfold top I;omega)
    (by
      intro x t
      have eq : good I J L x n=Finset.range n := by
        apply Finset.filter_true_of_mem
        intro d m
        have u := Finset.mem_range.mp m
        have := dl u
        have := hJ x d t u
        unfold usable top I;omega
      rw [eq,Finset.card_range])
    0 r (by omega) Y Z (fun x t => (hZ x t).2.1)
    (by
      intro x t y q e d u _ _
      have A := (hZ x t).2.2 d u _ (hJ x d t u).2.1
      have B := (hZ y q).2.2 d u _ (hJ y d q u).2.1
      rw [e] at A
      unfold val I; rw [abs_lt]
      constructor <;> linarith [A.1,A.2,B.1,B.2])
  rw [c,pow_add 2 (2*g) (n*L),pow_add 2 (2*g) (16*g),mul_left_comm,
    mul_left_comm (Y.card * _)] at z
  have t := Nat.le_of_mul_le_mul_left z (Nat.two_pow_pos _)
  rw [show 2*g+16*g=18*g by omega] at t
  have e : (T.card:ℝ)*2^(n*L) ≤ (Y.card:ℝ)*((18*g+1).choose n:ℝ)*2^(16*g) := by exact_mod_cast t
  have d : (P.card:ℝ) ≤ T.card+1 := by
    exact_mod_cast (show P.card ≤ T.card+1 by
      unfold T
      rw [Finset.card_erase_eq_ite]
      split <;> omega)
  have a : 1-4/Real.exp (g/2048:ℝ)-1/2^(16*g) ≤ (T.card:ℝ)/2^(16*g) := by
    rw [sub_le_iff_le_add, ← add_div]
    exact (ExplicitStart.dense g p).trans (div_le_div_of_nonneg_right d (by positivity))
  apply (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ)≤2^(n*L))).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact e

#print axioms bound
end
end IslandPortLiftSet
