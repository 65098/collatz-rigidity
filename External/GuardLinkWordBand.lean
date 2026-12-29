-- Lean 4.30.0-rc2. Exponential selection of a monotone near-translation from shared words.
import GuardLinkMonotone
import ForestWordPair
namespace GuardLinkWordBand
open GuardLinkPoolPhase ForestGateFamily ForestGateUniversal ForestPoolPairs
open IslandPortRatioPoolWord IslandPortRatioPoolMatch IslandPortRatioPalette IslandPortRatioRelay
open GuardDualTable GuardDualSlope Finset Classical
noncomputable section
variable {n : ℕ} {P Q : Pair n}
def delta (P Q : Pair n) (x y : ℕ) := (baseX P x:ℤ)-baseX Q y
theorem part (P : Pair n) (x) :
    baseX P x/2^cut n=word (atRow P x)%2^(GuardPackShape.base n-cut n) := by
  have u : cut n≤GuardPackShape.base n := by unfold cut GuardPackShape.base;omega
  have l : GuardPackShape.base n-cut n≤bits n := by
    have := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6
    unfold GuardPackShape.base bits;omega
  unfold baseX GuardDualStrip.low word
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)]
  conv_lhs => arg 1;arg 2;rw [show GuardPackShape.base n=cut n+(GuardPackShape.base n-cut n) by omega,pow_add]
  rw [Nat.mod_mul_right_div_self]
theorem window {x y} (e : word (atRow P x)=word (atRow Q y)) :
    |delta P Q x y|<(2:ℤ)^cut n := by
  have p := part P x
  rw [e,←part] at p
  have q := Nat.mod_add_div (baseX P x) (2^cut n)
  rw [p] at q
  have := Nat.mod_add_div (baseX Q y) (2^cut n)
  have := Nat.mod_lt (baseX P x) (Nat.two_pow_pos (cut n))
  have := Nat.mod_lt (baseX Q y) (Nat.two_pow_pos (cut n))
  unfold delta
  rw [abs_lt,show (2:ℤ)^cut n=↑((2:ℕ)^cut n) by norm_cast]
  omega
theorem thin {S : Finset ℕ} {f : ℕ → ℤ} {b d r : ℕ}
    (a : ∀ x∈S, |f x|<(2:ℤ)^b) (l : d≤b) (h : 2^(d+1)*(r*r)<S.card) :
    ∃ W⊆S,r<W.card ∧ (MonotoneOn f W ∨ AntitoneOn f W) ∧
      ∀ x∈W,∀ y∈W, (2:ℤ)^d*|f x-f y| < 2^b := by
  let M := (2:ℤ)^(b-d)
  let t := fun x => ((f x+2^b)/M).toNat
  have H : 0<M := by unfold M;positivity
  have E : (2:ℤ)^d*M=2^b := by unfold M;rw [←pow_add,Nat.add_sub_of_le l]
  have pos (x) (p : x∈S) : 0≤f x+2^b := by have := abs_lt.mp (a x p);omega
  have J (x) (p : x∈S) : (t x:ℤ)=(f x+2^b)/M :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (pos x p) H.le)
  have B (x) (p : x∈S) : t x∈range (2^(d+1)) := by
    apply mem_range.mpr
    zify
    rw [J x p,Int.ediv_lt_iff_lt_mul H,pow_succ,mul_right_comm,E]
    have := abs_lt.mp (a x p)
    omega
  have ex : ∃ i∈range (2^(d+1)),r*r<(S.filter fun x => t x=i).card := by
    by_contra! m
    apply h.not_ge
    calc
      _ ≤ ((range (2^(d+1))).biUnion fun i => S.filter fun x => t x=i).card :=
        card_le_card (fun x q => mem_biUnion.mpr ⟨_,B x q,mem_filter.mpr ⟨q,rfl⟩⟩)
      _ ≤ _ := card_biUnion_le.trans ((sum_le_sum m).trans (by simp))
  obtain ⟨i,_,u⟩ := ex
  obtain ⟨W,s,w,g⟩ := GuardLinkMonotone.mono _ f r u
  refine ⟨W,s.trans (filter_subset ..),w,g,?_⟩
  intro x p y q
  obtain ⟨P,v⟩ := mem_filter.mp (s p)
  obtain ⟨Q,o⟩ := mem_filter.mp (s q)
  have D : (f x+2^b)/M=(f y+2^b)/M := by rw [←J x P,←J y Q,v,o]
  have U := Int.emod_add_mul_ediv (f x+2^b) M
  rw [D] at U
  have := Int.emod_add_mul_ediv (f y+2^b) M
  have := Int.emod_lt_of_pos (f x+2^b) H
  have := Int.emod_lt_of_pos (f y+2^b) H
  have := Int.emod_nonneg (f x+2^b) H.ne'
  have := Int.emod_nonneg (f y+2^b) H.ne'
  exact (mul_lt_mul_of_pos_left (show |f x-f y|<M by rw [abs_lt];omega)
    (show (0:ℤ)<2^d by positivity)).trans_eq E
#print axioms thin
end
end GuardLinkWordBand
