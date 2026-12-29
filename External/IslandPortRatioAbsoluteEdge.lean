-- Lean 4.30.0-rc2. The second slot requires proximity to BOTH dyadic endpoints.
import IslandPortRatioAbsoluteLedger
namespace IslandPortRatioAbsoluteEdge
open GuardDualFuture ForestGateFamily StripPoolAfter StripNearTest StripPreSpan
open StripPoolSample StripPoolScale StripFuzzySpan StripPoolDynamic StripPoolVisit Finset Classical
noncomputable section
variable {n x y l m q : ℕ} {D : Finset ℕ}
def ends (n : ℕ) : Finset ℕ := {2^(height n-1)+1,2^height n}
theorem inside (a : 2^128≤n) : ends n⊆shell n := by
  have := (StripPoolRates.room a).1
  have t : 2^(height n-1)<(2:ℕ)^height n := Nat.pow_lt_pow_right (by decide) (by omega)
  intro z h
  simp only [ends,mem_insert,mem_singleton] at h
  apply mem_Ioc.mpr;omega
theorem pinch (a : 2^128≤n) (X : x∈shell n) (Y : y∈shell n) (t : m<l)
    (g : prec n*(2^l*x)≤(prec n+1)*(2^m*y)) :
    Around (2^(height n-1)+1) x (tol n-1) ∧ Around (2^height n) y (tol n-1) := by
  have f : 2^m*2≤2^l := Nat.pow_le_pow_right (by decide : 0<2) t
  have z : prec n*(2*x)≤(prec n+1)*y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
    linarith only [g,Nat.mul_le_mul_right (prec n*x) f]
  have A := mem_Ioc.mp X
  have B := mem_Ioc.mp Y
  have H := (StripPoolRates.room a).1
  have e : 2^height n=2^(height n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤height n)]
  have p : 2^height n≤prec n*rad n := by
    unfold rad prec;rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have r : 2*x≤y+rad n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<prec n from Nat.two_pow_pos _)
    linarith only [z,B.2,p]
  have b : rad n<tol n := by
    unfold rad tol StripPreSpan.g
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  unfold Around;omega
theorem unique (a : 2^128≤n) (d : Narrow n D)
    (X : x∈shell n) (Y : y∈shell n) (t : Strong n x y)
    (s : ∀ z∈ends n,Apart n z x) (b : Hits n D x q) (c : Hits n D y q) : False := by
  obtain ⟨u,h,l,L,G,i,r⟩ := b
  obtain ⟨v,k,m,R,J,j,w⟩ := c
  have e := StripPoolScale.compare a X Y L R G J (d _ i _ j)
  rw [r,w,mul_assoc,mul_assoc] at e
  have z := StripPoolScale.cancel (by positivity) e
  rcases lt_trichotomy (h+l) (k+m) with p|p|p
  · exact s _ (by simp [ends]) (pinch a Y X p z.2).2
  · rw [p] at z
    exact t.2 ⟨0,Nat.zero_le _,0,Nat.zero_le _,fun j w => by omega,fun j w => by omega,
      StripPoolScale.cancel (Nat.two_pow_pos _) z⟩
  exact s _ (by simp [ends]) (pinch a X Y p z.1).1
#print axioms unique
end
end IslandPortRatioAbsoluteEdge
