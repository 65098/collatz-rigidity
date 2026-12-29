import GuardLinkWordTight

namespace ForestJointBand
open Finset

theorem thin (E Z : Finset ℕ) (f : ℕ → ℕ → ℤ) {b d r : ℕ}
    (a : ∀ i∈E,∀ x∈Z, |f i x|<(2:ℤ)^b) (l : d+1≤b)
    (h : 2^((d+2)*E.card)*r<Z.card) :
    ∃ W⊆Z,r<W.card ∧ ∀ i∈E,∀ j∈E,∀ x∈W,∀ y∈W,
      (2:ℤ)^d*|(f i x-f j x)-(f i y-f j y)| < 2^b := by
  classical
  let M := (2:ℤ)^(b-(d+1))
  let t := fun i x => ((f i x+2^b)/M).toNat
  have H : 0<M := by unfold M;positivity
  have eq : (2:ℤ)^(d+1)*M=2^b := by unfold M;rw [←pow_add,Nat.add_sub_of_le l]
  have J (i) (u : i∈E) (x) (p : x∈Z) : (t i x:ℤ)=(f i x+2^b)/M := by
    have := abs_lt.mp (a i u x p)
    exact Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) H.le)
  have B (i) (u : i∈E) (x) (p : x∈Z) : t i x<2^(d+2) := by
    zify
    rw [J i u x p,Int.ediv_lt_iff_lt_mul H,pow_succ,mul_right_comm,eq]
    have := abs_lt.mp (a i u x p)
    omega
  let key (x : ℕ) (i : ↥E) : Fin (2^(d+2)) :=
    ⟨t i.val x % 2^(d+2),Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have ex : ∃ c : ↥E → Fin (2^(d+2)), r < (Z.filter fun x => key x=c).card := by
    by_contra! m
    apply h.not_ge
    calc
      _ ≤ (univ.biUnion fun c => Z.filter fun x => key x=c).card :=
        card_le_card (fun x q => mem_biUnion.mpr ⟨key x,mem_univ _,mem_filter.mpr ⟨q,rfl⟩⟩)
      _ ≤ _ := card_biUnion_le.trans ((sum_le_sum (fun c _ => m c)).trans (by simp [pow_mul]))
  obtain ⟨c,w⟩ := ex
  refine ⟨_,filter_subset _ Z,w,?_⟩
  intro i hi j hj x p y q
  obtain ⟨P,v⟩ := mem_filter.mp p
  obtain ⟨Q,o⟩ := mem_filter.mp q
  have diff (k) (u : k∈E) : |f k x-f k y|<M := by
    have e := congrArg Fin.val (congrFun (v.trans o.symm) ⟨k,u⟩)
    change t k x % 2^(d+2) = t k y % 2^(d+2) at e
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

open Lean in
run_cmd do
  let n := `ForestJointBand.thin
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.card_biUnion_le, `Int.emod_add_mul_ediv] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestJointBand
