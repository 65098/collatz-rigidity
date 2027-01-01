import FluxHeight
import SyracuseCriterion
namespace C2Residual
open Finset Classical GateTest NearLanding NearSites HeightGain

noncomputable def survivors (n k b : ℕ) := (sites n 0 k b).filter fun z => ¬Converges z

theorem persistent (n k b H : ℕ) : survivors n k b ⊆ sites n H k b := by
  intro z p
  obtain ⟨r,e⟩ := mem_filter.mp p
  exact (FluxHeight.siteEq e).mpr r

theorem uniform (n k : ℕ) (d : 20*k ≤ 100*n) :
    ∃ H ≥ 2, ∀ J ≥ H, ∀ b ∈ cuts n k, sites n J k b = survivors n k b := by
  obtain ⟨H,p,f⟩ := FluxHeight.finiteHeight (2^(100*n))
  refine ⟨H,p,?_⟩
  intro J q b B
  apply Subset.antisymm _ (persistent ..)
  intro z m
  have y := mem_Icc.mp (mem_filter.mp m).1
  have l := (mem_Icc.mp B).2.trans (Nat.sub_le ..)
  have e : ¬Converges z := fun a => miss (p.trans q) d m
    (monoHeight q (f z (y.2.trans (Nat.pow_le_pow_right (by decide) l)) a))
  exact mem_filter.mpr ⟨(FluxHeight.siteEq e).mp m,e⟩

theorem exact_min (n k : ℕ) (d : 20*k ≤ 100*n) :
    ∃ H ≥ 2, ∀ b ∈ cuts n k, IsLeast (Set.range fun J : ℕ => (sites n J k b).card)
      (survivors n k b).card ∧ (sites n H k b).card = (survivors n k b).card := by
  obtain ⟨H,p,f⟩ := uniform n k d
  refine ⟨H,p,?_⟩
  intro b B
  have e := congrArg Finset.card (f H le_rfl b B)
  refine ⟨⟨⟨H,e⟩,?_⟩,e⟩
  rintro _ ⟨J,rfl⟩
  exact card_le_card (persistent n k b J)

theorem eliminate :
    SyracuseCriterion.Bound ↔
      ∀ D L : ℕ, ∃ n k : ℕ, L < k ∧ k*k+k ≤ n ∧
        ∃ b ∈ cuts n k, D*(survivors n k b).card < 2^b := by
  constructor
  · intro h D L
    obtain ⟨n,k,a,d,H,_,b,B,u⟩ := h D L
    exact ⟨n,k,a,d,b,B,lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card (persistent n k b H))) u⟩
  intro h D L
  obtain ⟨n,k,a,d,b,B,u⟩ := h D L
  obtain ⟨H,p,f⟩ := uniform n k (by omega)
  exact ⟨n,k,a,d,H,p,b,B,by rw [f H le_rfl b B]; exact u⟩

#print axioms persistent
#print axioms uniform
#print axioms exact_min
#print axioms eliminate
end C2Residual
