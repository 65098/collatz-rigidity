-- Lean 4.30.0-rc2. Count a joint label once when it carries clock information.
import IslandPortLiftMulti
namespace IslandPortJointCost
open IslandPortMulti IslandRestart IslandPortShear IslandPortLocal Classical
noncomputable section
variable {S : Finset ℕ} {H L m n B : ℕ} {I J : ℕ → ℕ → ℕ} {D : ℕ → ℕ}
theorem multi {α : Type*} (s : S ⊆ Finset.range (2^H))
    (p : ∀ x∈S, ∀ d<n, First (D d) x (I x d) ∧ First (D d) (x+1) (J x d) ∧
      top I J x d ≤ H ∧ m+L ≤ top I J x d)
    (order : ∀ x∈S, ∀ d<n, ∀ e<n, d<e → top I J x d + L ≤ top I J x e)
    (count : ∀ x∈S, B ≤ (good I J L x n).card)
    (r : ℕ) (c : ∀ x∈S, x%2^m=r) (mh : m≤H)
    (Y : Finset α) (f : ℕ → α) (u : ∀ x∈S, f x∈Y)
    (timed : ∀ x∈S, ∀ y∈S, f x=f y → ∀ d<n, top I J x d=top I J y d)
    (a : ∀ x∈S, ∀ y∈S, f x=f y → ∀ d<n, top I J x d=top I J y d →
      usable I J L x d → |val D I J x d-val D I J y d|<1/2^L) :
    S.card*2^(m+B*L)≤Y.card*2^H := by
  rw [← smul_eq_mul,← Finset.sum_const,
    ← Finset.sum_fiberwise_of_maps_to (g:=f) (t:=Y) u (fun _ => (2:ℕ)^(m+B*L)),← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro label _
  let T := S.filter fun x => f x=label
  let W (x d : ℕ) := Finset.Ico (top I J x d-L) (top I J x d)
  let F (x : ℕ) := Finset.range m ∪ (good I J L x n).biUnion (W x)
  have sub : T ⊆ S := Finset.filter_subset _ _
  have range {x d : ℕ} (w : d∈good I J L x n) : d<n :=
    Finset.mem_range.mp (Finset.mem_filter.mp w).1
  have lo {x d : ℕ} (t : x∈T) (w : d∈good I J L x n) :
      m+L ≤ top I J x d ∧ min (I x d) (J x d) ≤ top I J x d-L := by
    have b := (p x (sub t) d (range w)).2.2.2
    have q : L≤top I J x d-min (I x d) (J x d) := (Finset.mem_filter.mp w).2
    unfold top at *;omega
  have free : ∀ x∈T, F x ⊆ Finset.range H := by
    intro x t i e
    rcases Finset.mem_union.mp e with b|b
    · exact Finset.range_mono mh b
    obtain ⟨d,w,v⟩ := Finset.mem_biUnion.mp b
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp v).2.trans_le (p x (sub t) d (range w)).2.2.1)
  apply le_trans _ (PathBudget.bound (sub.trans s) free ?_)
  · apply Finset.sum_le_sum
    intro x t
    apply Nat.pow_le_pow_right (by decide)
    have dis : Disjoint (Finset.range m) ((good I J L x n).biUnion (W x)) := by
      apply Finset.disjoint_left.mpr
      intro i k a
      obtain ⟨d,w,v⟩ := Finset.mem_biUnion.mp a
      have := lo t w
      have := Finset.mem_Ico.mp v
      have := Finset.mem_range.mp k
      omega
    unfold F
    rw [Finset.card_union_of_disjoint dis,Finset.card_range,Finset.card_biUnion]
    · apply Nat.add_le_add_left
      apply (Nat.mul_le_mul_right L (count x (sub t))).trans
      rw [← smul_eq_mul,← Finset.sum_const]
      apply Finset.sum_le_sum
      intro d w
      have := lo t w
      unfold W;rw [Nat.card_Ico];omega
    intro d w e v ne
    apply Finset.disjoint_left.mpr
    intro i j k
    have := Finset.mem_Ico.mp j
    have := Finset.mem_Ico.mp k
    rcases lt_or_gt_of_ne ne with b|b
    · have := order x (sub t) d (range w) e (range v) b;omega
    have := order x (sub t) e (range v) d (range w) b;omega
  intro x t i w y b e
  have j := sub t
  have k := sub b
  rcases Finset.mem_union.mp w with m'|o
  · exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (Finset.mem_range.mp m' : i+1≤m))
      (show x ≡ y [MOD 2^m] from (c x j).trans (c y k).symm)
  obtain ⟨d,v,V⟩ := Finset.mem_biUnion.mp o
  obtain ⟨l,q⟩ := Finset.mem_Ico.mp V
  obtain ⟨M,N,U,_⟩ := p x j d (range v)
  obtain ⟨P,Q,R,_⟩ := p y k d (range v)
  have eq : f x=f y := (Finset.mem_filter.mp t).2.trans (Finset.mem_filter.mp b).2.symm
  have same := timed x j y k eq d (range v)
  have E := a x j y k eq d (range v) same (Finset.mem_filter.mp v).2
  have o := (lo t v).2.trans l
  unfold top at l q same
  have w := lastBits M N P Q e o (by omega) (by omega) E
  exact Nat.ModEq.of_dvd (pow_dvd_pow 2 q) (show x ≡ y [MOD 2^max (I x d) (J x d)] from w)
open IslandPortLiftMulti IslandPortLiftPath StripPrice StripExtensions
theorem bound {g L n : ℕ} (p : 0<g) (a : 0<L) (b : n*L≤g) (Y : Finset (ℕ → ℕ × ℝ))
    (v : ∀ t∈passes (2*g) (2*g) g 0 1, 0<t → ∃ z∈Y, ∀ d<n, ∀ j,
      First (depth g L d) (2^(2*g)*t+1) j →
      (z d).1=j ∧ skew (2^(2*g)*t) (depth g L d) (depth g L d) j ∈ Set.Ico (z d).2 ((z d).2+1/2^L)) :
    (1-4/Real.exp (g/2048:ℝ)-1/2^(16*g))*2^(n*L) ≤ (Y.card:ℝ) := by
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
  have w (y : ℕ) : ∃ z : ℕ → ℕ × ℝ, y∈S → Full (2*g) (2*g) g y (y+1) ∧
      z∈Y ∧ ∀ d<n, ∀ j, First (D d) (y+1) j →
      (z d).1=j ∧ skew y (D d) (D d) j ∈ Set.Ico (z d).2 ((z d).2+1/2^L) := by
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
  have z := multi (I:=I) (J:=J) (D:=D) (n:=n) (B:=n) (L:=L) (m:=2*g) s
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
      intro x t y q e d u
      have A := ((hZ x t).2.2 d u _ (hJ x d t u).2.1).1
      have B := ((hZ y q).2.2 d u _ (hJ y d q u).2.1).1
      rw [e] at A
      have := hJ x d t u
      have := hJ y d q u
      unfold top I;omega)
    (by
      intro x t y q e d u _ _
      have A := (hZ x t).2.2 d u _ (hJ x d t u).2.1
      have B := (hZ y q).2.2 d u _ (hJ y d q u).2.1
      rw [e] at A
      unfold val I; rw [abs_lt]
      constructor <;> linarith [A.2.1,A.2.2,B.2.1,B.2.2])
  rw [c,pow_add 2 (2*g) (n*L),pow_add 2 (2*g) (16*g),mul_left_comm,
    mul_left_comm Y.card] at z
  have t := Nat.le_of_mul_le_mul_left z (Nat.two_pow_pos _)

  have e : (T.card:ℝ)*2^(n*L) ≤ (Y.card:ℝ)*2^(16*g) := by exact_mod_cast t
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
end IslandPortJointCost
