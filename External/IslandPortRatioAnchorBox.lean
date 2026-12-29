-- Lean 4.30.0-rc2. Simultaneous endpoint compression at the true minimum column height.
import IslandPortRatioAnchorSelect
namespace IslandPortRatioAnchorBox
open IslandPortRatioAnchorSelect IslandPortRatioHiddenBox
open IslandPortRatioPoolWord IslandPortRatioHiddenList GuardLinkWordBand GuardLinkPoolPhase
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolBlind StripPoolSample
open Finset Classical GuardDualSlope
noncomputable section
variable {n k : ℕ} {P : Pair n} {x y : ℕ}
theorem side {L : ℕ} (h : 2^128≤n) (kl : k≤height n)
    (up : ∀ j,(n+1)^6+L≤(row P).h j) (p : real P) (u : x∈rows P) (v : y∈rows P)
    (e : cell n (k-L) (word (atRow P x))=cell n (k-L) (word (atRow P y))) (j b) :
    value P j b x≤value P j b y+2^(height n-k) := by
  have r : a P j b*2^(cut n+L)≤m P j b := by exact_mod_cast slopeLift h p up j b
  have d : 2^cut n*2^(height n-(k-L))≤2^(cut n+L)*2^(height n-k) := by
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have q := Nat.mul_le_mul_left (a P j b) (Nat.add_le_add_right (close e).le (flag P j b))
  have l : a P j b*(baseX P x+flag P j b)≤
      a P j b*(baseX P y+flag P j b)+m P j b*2^(height n-k) := by
    linarith only [q,Nat.mul_le_mul_left (a P j b) d,Nat.mul_le_mul_right (2^(height n-k)) r]
  have o := Nat.div_le_div_right (c:=m P j b) l
  rw [Nat.add_mul_div_left _ _ (pos P j b)] at o
  rw [formula p u,formula p v];omega

#print axioms side
end
end IslandPortRatioAnchorBox
