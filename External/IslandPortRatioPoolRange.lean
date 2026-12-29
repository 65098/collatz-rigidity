-- Lean 4.30.0-rc2. The tolerance exceeds the whole range in which a forbidden band is visible.
import IslandPortRatioPalette
namespace IslandPortRatioPoolRange
open ForestGateFamily ForestGateUniversal ForestPoolPairs GuardLinkFan GuardDualTable
open StripFuzzySpan StripPreSpan StripGateClock Finset Classical IslandPortRatioBlind
noncomputable section
variable {n K h s v w : ℕ}
theorem slack (a : 2^128≤n) :
    (n+2)^6-(n+1)^6+gap ((n+2)^6)+10≤g n-3 := by
  have r := logBound a
  unfold IslandPortRatioWindows.width at r
  have t : (n+2)^6+n+20≤(n+1)^6+g n := by
    have u : 2000*((n+2)^6-(n+1)^6+n+20)≤(n+1)^6 := by
      have l : 100000≤n := by omega
      clear a r
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
      ring_nf;omega
    have e : (n+2)^6-(n+1)^6+n+20≤g n := by
      rw [g,height,Nat.le_div_iff_mul_le (by decide : 0<200),Nat.le_div_iff_mul_le (by decide : 0<10)]
      linarith
    omega
  have := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6
  omega

theorem distant (a : 2^128≤n) (x : ¬Around v w (tol n)) :
    (2:ℤ)^(g n-3) < |(v:ℤ)-w| := by
  unfold Around tol at x
  rw [show (2:ℤ)^(g n-3)=((2^(g n-3):ℕ):ℤ) by norm_cast,lt_abs]
  omega

theorem beyond (a : 2^128≤n) (x : ¬Around v w (tol n))
    (e : |(v:ℤ)-w|<(2:ℤ)^(s+1)) (p : InBlock K n) (q : InBlock h n) :
    h-K+gap ((n+2)^6)+10≤s := by
  have m := (distant a x).trans e
  have b := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp m
  have u := slack a
  have := p.1
  have := q.2
  omega

theorem incompatible (a : 2^128≤n) (p : InBlock K n) (q : InBlock h n)
    (x : ¬Around v w (tol n)) :
    16*(2:ℤ)^(h-K)+2 < |(v:ℤ)-w| := by
  have u := slack a
  have := p.1
  have := q.2
  have m := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show h-K+5≤g n-3 by omega)
  rw [pow_add] at m
  have t : (1:ℤ)≤2^(h-K) := one_le_pow₀ (by decide)
  linarith only [m,t,distant a x]
#print axioms beyond
#print axioms incompatible
end
end IslandPortRatioPoolRange
