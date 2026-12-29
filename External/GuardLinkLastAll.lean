-- Lean 4.30.0-rc2. Early cross-column displacement and late parity separation on the very same pairs.
import GuardLinkLastJoint
namespace GuardLinkLastAll
open GuardLinkLastResult
open ForestGateFamily Finset Classical GuardDualTable GuardDualSlope
open IslandPortRatioDirectPack IslandPortRatioFutureAvoid Clock24 CrossScale
open IslandPortRatioFutureJoint IslandPortRatioFutureSync Filter GateTest
open GuardLinkLastBall GuardLinkLastMass
variable {n : ℕ} {D : ℕ → Data n}

def Both (D : ℕ → Data n) :=
  ∃ U⊆range (sizeN n),2^(height n/10000)<U.card ∧ Opposite D U ∧
    (∃ T : IslandPortRatioFutureCode.Times n,∀ i∈U,∀ j∈U,IslandPortRatioFutureCode.Together (D i) (D j) T) ∧
    (∀ i∈U,∀ k∈U,i≠k → ∀ b,GuardLinkLastEarly.Moving (D i) (D k) b) ∧
    (∀ l c,∀ t≤start n+GuardLinkLastBall.gap n,Set.InjOn (fun i => run (out (D i) l c) t) U) ∧
    (∀ i∈U,∀ k∈U,i≠k → ∀ l c,GuardLinkLastBall.gap n<(Diff n (out (D i) l c) (out (D k) l c)).card) ∧
    ∀ i∈U,∀ j∈U,∀ l c,∀ t≥height n,
      run (out (D i) l c) t=run (out (D j) l c) t ∧
      odds (out (D i) l c) t=odds (out (D j) l c) t

theorem both (a : 2^128≤n) (p : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (h : Joint D) : Both D := by
  obtain ⟨V,s,d,o,T,b,sync,e,_⟩ := h
  have small (j : Fin (n+1) × Bool) (i) (_I : i∈V) :=
    GuardLinkLastMass.mass a p r s j (fun k K m M => e k K m M j.1 j.2 _ (b j.1 j.2).2) (state D j i)
  let E := fun (j : Fin (n+1) × Bool) i k =>
    near n (state D j i) (state D j k) ∨ GuardLinkMotionMany.Near (D i) (D k) j.2
  have cap (j) (i) (I : i∈V) : (V.filter (E j i)).card≤cost n*2 := by
    unfold E
    rw [filter_or,mul_two]
    apply (card_union_le ..).trans
    apply Nat.add_le_add (small j i I)
    apply (GuardLinkLastEarly.few a p s sync i j.2).trans
    unfold cost
    rw [←pow_add]
    have := (StripPoolRates.room a).1
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have room : Fintype.card (Fin (n+1) × Bool)*(cost n*2)*2^(height n/10000)≤2^(2015*height n/10000) := by
    have size : 1000000*(n+100)≤height n := by
      rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
      have l : 1000≤n := by omega
      clear a
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
      ring_nf;omega
    have l : Fintype.card (Fin (n+1) × Bool) ≤ 2^(n+2) := by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l))
    unfold cost
    rw [←pow_add,←pow_succ,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨U,u,g,z⟩ := GuardLinkLastJoint.select V E _ _
    (fun j i => Or.inl (by simp [near,agree]))
    (fun j i k v => v.imp GuardLinkLastBall.symm GuardLinkMotionMany.symm) cap (room.trans_lt d)
  have m (i) (I : i∈U) (k) (K : k∈U) (ne : i≠k) (l) (c) :
      GuardLinkLastBall.gap n<(Diff n (out (D i) l c) (out (D k) l c)).card :=
    different (fun y => z i I k K ne (l,c) (.inl y))
  refine ⟨U,u.trans s,g,fun i I j J => o i (u I) j (u J),⟨T,fun i I j J => sync i (u I) j (u J)⟩,?_,?_,m,?_⟩
  · intro i I k K ne c
    exact GuardLinkLastEarly.moving a (p.1 i (mem_range.mp (s (u I)))).1 (p.1 k (mem_range.mp (s (u K)))).1
      (sync i (u I) k (u K)) c (fun v => z i I k K ne (0,c) (.inr v))
  · intro l c t v i I j J eq
    by_contra ne
    exact delay v (m i I j J ne l c) eq
  intro i I j J l c y Y
  exact e i (u I) j (u J) l c _ ((b l c).2.trans Y)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : ℕ → Data n,Pool D ∧ Joint D ∧ Both D := by
  apply (IslandPortRatioFutureJoint.forced bad).mono
  rintro n ⟨a,_,_,_,_,_,D,p,r,_,j⟩
  exact ⟨D,p,j,both a.1 p r j⟩
#print axioms forced
end GuardLinkLastAll
