-- Lean 4.30.0-rc2. Adapted from ForestJointBand.thin. Skip the zero coordinate, use the extra height.
import IslandPortRatioPeak

namespace IslandPortRatioAnchor
open Finset

theorem thin (E Z : Finset ℕ) (f : ℕ → ℕ → ℤ) {b d r L o : ℕ} (v0 : o∈E) (zero : ∀ x∈Z, f o x=0)
    (a : ∀ i∈E,∀ x∈Z, |f i x|<(2:ℤ)^b) (l : d+1≤b+L)
    (h : 2^((d+2-L)*(E.card-1))*r<Z.card) :
    ∃ W⊆Z,r<W.card ∧ ∀ i∈E,∀ j∈E,∀ x∈W,∀ y∈W,
      (2:ℤ)^d*|(f i x-f j x)-(f i y-f j y)| < 2^(b+L) := by
  classical
  by_cases p0 : d+2≤L
  · rw [Nat.sub_eq_zero_of_le p0,zero_mul,pow_zero,one_mul] at h
    refine ⟨Z,Subset.rfl,h,?_⟩
    intro i u j v x p y q
    have z : |(f i x-f j x)-(f i y-f j y)| < 2^b*4 := by
      have := abs_lt.mp (a i u x p)
      have := abs_lt.mp (a i u y q)
      have := abs_lt.mp (a j v x p)
      have := abs_lt.mp (a j v y q)
      rw [abs_lt];omega
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left z (show (0:ℤ)<2^d by positivity))
    rw [show (4:ℤ)=2^2 by decide,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  let M := (2:ℤ)^(b+L-(d+1))
  let t := fun i x => ((f i x+2^b)/M).toNat
  have H : 0<M := by unfold M;positivity
  have eq : (2:ℤ)^(d+1)*M=2^(b+L) := by unfold M;rw [←pow_add,Nat.add_sub_of_le l]
  have J (i) (u : i∈E) (x) (p : x∈Z) : (t i x:ℤ)=(f i x+2^b)/M := by
    have := abs_lt.mp (a i u x p)
    exact Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) H.le)
  have B (i) (u : i∈E) (x) (p : x∈Z) : t i x<2^(d+2-L) := by
    zify
    rw [J i u x p,Int.ediv_lt_iff_lt_mul H]
    have f0 : (2:ℤ)^(d+2-L)*M=2^b*2 := by
      unfold M;rw [←pow_add,show d+2-L+(b+L-(d+1))=b+1 by omega,pow_succ]
    rw [f0]
    have := abs_lt.mp (a i u x p)
    omega
  let key (x : ℕ) (i : ↥(E.erase o)) : Fin (2^(d+2-L)) :=
    ⟨t i.val x % 2^(d+2-L),Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have ex : ∃ c : ↥(E.erase o) → Fin (2^(d+2-L)), r < (Z.filter fun x => key x=c).card := by
    by_contra! m
    apply h.not_ge
    calc
      _ ≤ (univ.biUnion fun c => Z.filter fun x => key x=c).card :=
        card_le_card (fun x q => mem_biUnion.mpr ⟨key x,mem_univ _,mem_filter.mpr ⟨q,rfl⟩⟩)
      _ ≤ _ := card_biUnion_le.trans ((sum_le_sum (fun c _ => m c)).trans (by simp [pow_mul,card_erase_of_mem v0]))
  obtain ⟨c,w⟩ := ex
  refine ⟨_,filter_subset _ Z,w,?_⟩
  intro i hi j hj x p y q
  obtain ⟨P,v⟩ := mem_filter.mp p
  obtain ⟨Q,o1⟩ := mem_filter.mp q
  have diff (k) (u : k∈E) : |f k x-f k y|<M := by
    by_cases n : k=o
    · subst k;rw [zero x P,zero y Q,sub_self,abs_zero];exact H
    have e := congrArg Fin.val (congrFun (v.trans o1.symm) ⟨k,mem_erase.mpr ⟨n,u⟩⟩)
    change t k x % 2^(d+2-L) = t k y % 2^(d+2-L) at e
    rw [Nat.mod_eq_of_lt (B k u x P), Nat.mod_eq_of_lt (B k u y Q)] at e
    have D : (f k x+2^b)/M=(f k y+2^b)/M := by rw [←J k u x P,←J k u y Q,e]
    have U := Int.emod_add_mul_ediv (f k x+2^b) M
    rw [D] at U
    have := Int.emod_add_mul_ediv (f k y+2^b) M
    have := Int.emod_lt_of_pos (f k x+2^b) H
    have := Int.emod_lt_of_pos (f k y+2^b) H
    have := Int.emod_nonneg (f k x+2^b) H.ne'
    have := Int.emod_nonneg (f k y+2^b) H.ne'
    rw [abs_lt];omega
  have di := abs_lt.mp (diff i hi)
  have dj := abs_lt.mp (diff j hj)
  have s : |(f i x-f j x)-(f i y-f j y)| < 2*M := by rw [abs_lt];omega
  exact (mul_lt_mul_of_pos_left s (show (0:ℤ)<2^d by positivity)).trans_eq
    (by rw [←mul_assoc,←pow_succ];exact eq)

#print axioms thin
end IslandPortRatioAnchor
