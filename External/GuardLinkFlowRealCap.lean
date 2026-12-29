-- Lean 4.30.0-rc2. A fixed source prefix makes the absolute clock injective.
import GuardLinkFlowReal
namespace GuardLinkFlowRealCap
open ForestGateFamily FloorVisits Clock24 ForestGateUniversal GuardLinkFlowAvoid
open StripGateClock StripTriStamp StripPreSpan StripPoolAfter GuardLinkFlowClock Finset Classical
variable {n H x y z v t : ℕ}
def coarse (n H : ℕ) := H-height n+(g n-5)
theorem exclude (a : 2^128≤n) (h : InBlock H n)
    (p : Landing (2^height n) x z t) (q : Landing (2^height n) y v t)
    (r : 0<t) (s : t≤6*(n+2)^6) (X : 2^H≤x) (Y : 2^H≤y)
    (l : x≤y+2^coarse n H) (u : y≤x+2^coarse n H) : ¬Strong n z v := by
  obtain ⟨S,_,_⟩ := GuardLinkFlowClock.scale a h
  have f := (Nat.mul_le_mul_left 16 s).trans S
  have h0 := high a
  have h1 : height n≤H := by have := h.1;unfold height;omega
  have h2 := IslandPortRatioBlind.logBound a
  unfold IslandPortRatioWindows.width at h2
  have g0 : gap ((n+2)^6)≤g n-5 := by unfold g;omega
  have L : 4*2^coarse n H≤2^H := by
    rw [show 4=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold coarse g;omega)
  have eq := le_antisymm (one q p r f (by omega)) (one p q r f (by omega))
  have d := GuardPackSpace.window p eq q rfl Y l
  have e := GuardPackSpace.window q eq.symm p rfl X u
  have o := (ForestGateFiber.oddCount x t).trans_lt (s.trans_lt
    ((show 6*(n+2)^6<2^gap ((n+2)^6) from Nat.lt_log2_self).trans_le
      (Nat.pow_le_pow_right (by decide) g0)))
  have w : height n+coarse n H-H=g n-5 := by unfold coarse;omega
  rw [w] at d e
  have V : tol n=2^(g n-5)*4 := by
    unfold tol
    rw [show g n-3=g n-5+2 by unfold g;omega,pow_add];rfl
  exact fun b => b.1 ⟨by omega,by omega⟩

theorem cap (a : 2^128≤n) (h : InBlock H n) {S : Finset ℕ} (x z t : ℕ → ℕ)
    (land : ∀ i∈S,2^H≤x i ∧ Landing (2^height n) (x i) (z i) (t i) ∧ 0<t i ∧ t i≤6*(n+2)^6)
    (close : ∀ i∈S,∀ j∈S,x i≤x j+2^coarse n H)
    (far : ∀ i∈S,∀ j∈S,i≠j → Strong n (z i) (z j)) :
    Set.InjOn t S ∧ S.card ≤ 6*(n+2)^6 := by
  have q : Set.InjOn t S := by
    intro i I j J e
    obtain ⟨X,p,r,s⟩ := land i I
    obtain ⟨Y,v,_⟩ := land j J
    rw [←e] at v
    by_contra ne
    exact exclude a h p v r s X Y (close i I j J) (close j J i I) (far i I j J ne)
  have sub : S.image t ⊆ Ioc 0 (6*(n+2)^6) := by
    intro v V
    obtain ⟨i,I,rfl⟩ := mem_image.mp V
    exact mem_Ioc.mpr (land i I).2.2
  exact ⟨q,by simpa [card_image_of_injOn q] using card_le_card sub⟩
#print axioms cap
end GuardLinkFlowRealCap
