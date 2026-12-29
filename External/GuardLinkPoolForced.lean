-- Lean 4.30.0-rc2. All-column shared order while retaining separated designated endpoints.
import GuardLinkPoolExtract
namespace GuardLinkPoolForced
open ForestGateFamily ForestGateUniversal ForestPoolPairs GuardLinkFan GuardDualTable
open StripFuzzySpan StripPreSpan StripGateClock Finset Classical Filter GateTest
open IslandPortRatioPalette IslandPortRatioPoolRange IslandPortRatioPoolMatch IslandPortRatioPoolWord
open IslandPortRatioPoolJoint GuardLinkPoolExtract GuardLinkPoolPhase IslandPortRatioRelay
noncomputable section
variable {n : ℕ}
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∀ r≤24, ∃ (f : ℕ → Pair n) (W : Finset ℕ),
      2^((97-4*r)*height n/100)<W.card ∧ (∀ i∈W,real (f i)) ∧
      Uniform f W r ∧ ∀ i∈W,∀ j∈W,i≠j →
        key (f i)=key (f j) ∧ ¬Around (f i).v (f j).v (tol n) ∧
        ∀ K h, InBlock K n → InBlock h n →
          16*(2:ℤ)^(h-K)+2 < |((f i).v:ℤ)-(f j).v| ∧
          ∀ s, |((f i).v:ℤ)-(f j).v|<(2:ℤ)^(s+1) → h-K+gap ((n+2)^6)+10≤s := by
  apply ((IslandPortRatioPoolJoint.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨g,a⟩ r b
  obtain ⟨f,V,t,p,h,e⟩ := g r b
  have K (x) (u : x∈V) (z) (v : z∈V) : key (f x)=key (f z) := by
    by_cases E : x=z
    · rw [E]
    exact (e x u z v E).1
  obtain ⟨W,s,d,c⟩ := GuardLinkPoolExtract.extract h p K ((GuardLinkPoolExtract.room a b).trans_lt t)
  exact ⟨f,W,d,fun i u => p i (s u),c,fun i u j v => e i (s u) j (s v)⟩
theorem translation {E : Finset ℕ} {P : Pair n} {f : ℕ → ℤ}
    (s : E.Nonempty)
    (h : ∀ y∈E,∀ w∈E,∀ j b,(a P j b:ℤ)*|f y-f w|<m P j b) :
    ∃ t : ℤ, ∀ y∈E, t≤f y ∧ ∀ j b, (a P j b:ℤ)*(f y-t)<m P j b := by
  obtain ⟨w,p,q⟩ := exists_min_image E f s
  refine ⟨f w,fun y g => ⟨q y g,fun j b => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans_lt (h y g w p j b)
#print axioms forced
#print axioms translation
end
end GuardLinkPoolForced
