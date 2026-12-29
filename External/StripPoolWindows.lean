-- Lean 4.30.0-rc2. All adjusted windows share the same quadratic payment.
import StripPoolQuadratic
namespace StripPoolWindows
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong Classical
open StripPoolQuadratic StripPoolDefect
variable {W U : Finset ℕ} {X Z T P J F : ℕ → ℕ}

theorem ledger (z : ∀ i∈W,Z i∈shell n)
    (g : ∀ i∈W,∀ j∈W,i≠j → Shield n (Z i) (Z j))
    (L : ∀ i∈W,Landing (2^height n) (X i) (Z i) (T i))
    (H : (∑ i∈W,odds (X i) (T i))≤2^s) :
    (∑ i∈W,bin n (X i) (T i))≤4*GuardLinkTopWindow.K n*(s+2) := by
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
  exact_mod_cast q

def cell (W : Finset ℕ) (F : ℕ → ℕ) (v : ℕ) := W.filter (fun i => F i=v)

theorem total (a : 2^128≤n) (z : ∀ i∈W,Z i∈shell n)
    (g : ∀ i∈W,∀ j∈W,i≠j → Shield n (Z i) (Z j))
    (L : ∀ i∈W,Landing (2^height n) (X i) (Z i) (T i))
    (H : (∑ i∈W,odds (X i) (T i))≤2^s)
    (d : ∀ i∈W,F i∈U) (w : ∀ v∈U,Aligned n (cell W F v) X T P J) :
    (∑ v∈U,(cell W F v).card^2) ≤ W.card+8*GuardLinkTopWindow.K n*(s+2) ∧
    W.card^2 ≤ U.card*(W.card+8*GuardLinkTopWindow.K n*(s+2)) := by
  have e : ∑ v∈U,(cell W F v).card=W.card := by
    simpa [cell] using (Finset.sum_fiberwise_of_maps_to (g:=F) (t:=U) d (fun _ => (1:ℕ)))
  have h : (∑ v∈U,(cell W F v).card^2) ≤ W.card+8*GuardLinkTopWindow.K n*(s+2) := by
    apply le_trans (b:=∑ v∈U,((cell W F v).card+2*∑ i∈cell W F v,bin n (X i) (T i)))
    · apply sum_le_sum
      intro v V
      have f : cell W F v ⊆ W := filter_subset ..
      rw [sq]
      exact paid a (fun _ i => z _ (f i)) (fun _ i _ j => g _ (f i) _ (f j))
        (fun _ i => L _ (f i)) (w v V)
    rw [sum_add_distrib,e,←mul_sum]
    have eq : ∑ v∈U,∑ i∈cell W F v,bin n (X i) (T i) = ∑ i∈W,bin n (X i) (T i) :=
      Finset.sum_fiberwise_of_maps_to (g:=F) (t:=U) d _
    rw [eq]
    linarith only [ledger z g L H]
  refine ⟨h,?_⟩
  apply le_trans _ (Nat.mul_le_mul_left U.card h)
  conv_lhs => rw [←e]
  exact sq_sum_le_card_mul_sum_sq

#print axioms ledger
#print axioms total
end
end StripPoolWindows
