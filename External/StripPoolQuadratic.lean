-- Lean 4.30.0-rc2. Quadratic payment for distinct landing targets in one adjusted window.
import StripPoolDefect
import ForestOrbitPack
namespace StripPoolQuadratic
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong Classical
open StripPoolDefect

theorem charge (S : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) (a : S.card≤k)
    (h : ∀ i∈S,∀ j∈S,f i<k → f j<k → f i=f j → i=j) :
    S.card*S.card ≤ S.card+2*(∑ i∈S,f i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · simp [e]
    obtain ⟨i,I,J⟩ := exists_max_image S f e
    have v : S.card≤f i+1 := by
      by_cases p : f i<k
      · apply le_trans _ (card_range (f i+1)).le
        exact card_le_card_of_injOn f (fun j g => mem_range.mpr (Nat.lt_succ_of_le (J j g)))
          (fun j g l u => h j g l u ((J j g).trans_lt p) ((J l u).trans_lt p))
      omega
    have c := ih (S.erase i) (erase_ssubset I) ((card_le_card (erase_subset ..)).trans a)
      (fun j g l u => h j (mem_erase.mp g).2 l (mem_erase.mp u).2)
    have u := card_erase_add_one I
    rw [←sum_erase_add _ _ I,←u]
    linarith only [c,u,v]

variable {W : Finset ℕ} {X Z T P J : ℕ → ℕ}
def Aligned (n : ℕ) (W : Finset ℕ) (X T P J : ℕ → ℕ) :=
  ∀ i∈W,∀ j∈W,i≠j →
    P i+odds (X j) (T j) ≤ P j+odds (X i) (T i)+depth n ∧
    shiftedClose n (X i) (X j) (P i) (P j) (J i) (J j)

theorem paid (a : 2^128≤n) (z : ∀ i∈W,Z i∈shell n)
    (g : ∀ i∈W,∀ j∈W,i≠j → Shield n (Z i) (Z j))
    (L : ∀ i∈W,Landing (2^height n) (X i) (Z i) (T i)) (w : Aligned n W X T P J) :
    W.card*W.card ≤ W.card+2*(∑ i∈W,bin n (X i) (T i)) := by
  have k : 1<GuardLinkTopWindow.K n := by
    have := (StripPoolRates.room a).1
    unfold GuardLinkTopWindow.K StripPreSpan.g
    exact one_lt_pow₀ (by decide) (by omega)
  have H := ForestOrbitPack.pack (b:=0) W Z z g (Nat.zero_le _) (by simpa using k)
  simp only [zero_add,mul_one] at H
  have pos (i) (u : i∈W) : 0<Z i := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (z i u)).1
  have low (i) (b : bin n (X i) (T i)<GuardLinkTopWindow.K n) : 2*err (X i) (T i)≤1 := by
    have u := Nat.lt_floor_add_one (4*(GuardLinkTopWindow.K n:ℝ)*err (X i) (T i))
    have l : (bin n (X i) (T i):ℝ)+1≤GuardLinkTopWindow.K n := by exact_mod_cast b
    unfold bin at l
    have p : (0:ℝ)<GuardLinkTopWindow.K n := by exact_mod_cast (Nat.zero_lt_of_lt k)
    apply le_of_mul_le_mul_left _ p
    linarith only [l,u,p]
  apply charge _ _ _ H
  intro i u j v c d e
  by_contra ne
  exact separated (g _ u _ v ne) (L _ u) (L _ v) (pos i u) (pos j v)
    (w _ u _ v ne).1 (w _ v _ u (Ne.symm ne)).1 (low i c) (low j d) (w _ u _ v ne).2 e

theorem bound (a : 2^128≤n) (z : ∀ i∈W,Z i∈shell n)
    (g : ∀ i∈W,∀ j∈W,i≠j → Shield n (Z i) (Z j))
    (L : ∀ i∈W,Landing (2^height n) (X i) (Z i) (T i)) (w : Aligned n W X T P J)
    (H : (∑ i∈W,odds (X i) (T i))≤2^s) :
    W.card*W.card ≤ W.card+8*GuardLinkTopWindow.K n*(s+2) := by
  have inj : Set.InjOn Z W := by
    intro i u j v e
    by_contra ne
    have h := (g _ u _ v ne).1.1
    rw [e] at h
    exact h ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  have B := StripPoolSum.total L inj H
  have q : ((∑ i∈W,bin n (X i) (T i):ℕ):ℝ)≤4*(GuardLinkTopWindow.K n:ℝ)*(s+2:ℝ) := by
    rw [Nat.cast_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_left B (by positivity : (0:ℝ)≤4*GuardLinkTopWindow.K n))
    rw [mul_sum]
    apply sum_le_sum
    intro i u
    obtain ⟨h,l,_⟩ := StripPoolDefect.bound (L i u) (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (z i u)).1)
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left l (by positivity))
  have d : (∑ i∈W,bin n (X i) (T i))≤4*GuardLinkTopWindow.K n*(s+2) := by exact_mod_cast q
  linarith only [paid a z g L w,d]

#print axioms charge
#print axioms paid
#print axioms bound
end
end StripPoolQuadratic
