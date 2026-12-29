-- Lean 4.30.0-rc2. One fixed bound for a pair of source and landing windows.
import GuardLinkTopCells
namespace GuardLinkTopCount
open GuardLinkTopCells
open GuardLinkTopPair GuardLinkTopWindow FloorVisits Clock24
open StripPoolFour
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open IslandPortRatioOrdered StripPoolVisit StripPoolDynamic GuardDualTable Filter GateTest
noncomputable section
variable {n a x z v : ℕ} {f : ℕ → Sample n} {W E U I Y : Finset ℕ}
  {r : ℕ → ℕ → ℕ}
def HitsBox (n : ℕ) (U : Finset ℕ) (lo z : ℕ) :=
  lo≤z ∧ z≤lo+GuardLinkTopCells.diameter n ∧
  ∃ x t l : ℕ, Landing (2^height n) x z t ∧ t≤M n ∧ 2^l*x∈U
def HasCode (n : ℕ) (U : Finset ℕ) (lo z : ℕ) (i : Fin 121) :=
  lo≤z ∧ z≤lo+GuardLinkTopCells.diameter n ∧ VisitCell n U z (chunk n) i.val
theorem oddsBound (a0 : 2^128≤n) {t : ℕ} (L : Landing (2^height n) x z t)
    (d : t≤M n) : odds x t<121*(chunk n+1) := by
  have h := (sizes a0).2
  have b : 3^odds x t ≤ 2^t := by
    by_cases e : t=0
    · have := ForestGateFiber.oddCount x t
      rw [show odds x t=0 by omega,e]; simp
    have r : 2^height n<x := L.2.2 0 (by omega)
    have w := (GuardLinkTopWindow.line L 0).2
    simp only [pow_zero,one_mul,add_zero] at w
    exact Nat.le_of_mul_le_mul_right (w.trans (Nat.mul_le_mul_left _ (L.2.1.trans r.le))) ((Nat.two_pow_pos _).trans r : 0<x)
  have c : 2^(19*(odds x t/12)) ≤ 2^t := by
    calc
      _ ≤ 3^(12*(odds x t/12)) := by
        rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := (Nat.pow_le_pow_right (by decide) (by omega : 12*(odds x t/12)≤odds x t)).trans b
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp c
  have := GuardLinkFlowAvoid.high a0
  unfold chunk at *
  omega
theorem code (a0 : 2^128≤n) {lo : ℕ} (h : HitsBox n U lo z) :
    ∃ i : Fin 121,HasCode n U lo z i := by
  obtain ⟨b,c,x,t,l,L,d,e⟩ := h
  have r : odds x t/(chunk n+1)<121 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (oddsBound a0 L d)
  exact ⟨⟨_,r⟩,b,c,x,t,l,L,d,e,rfl⟩
theorem conflict (a0 : 2^128≤n) (h : wide n U) (Z : z∈shell n) (V : v∈shell n)
    (s : Strong n z v) {lo : ℕ} {i j : Fin 121}
    (b : HasCode n U lo z i) (c : HasCode n U lo v j) (e : i=j) : False := by
  subst j
  obtain ⟨l,r,w⟩ := b
  obtain ⟨t,m,q⟩ := c
  exact GuardLinkTopCells.unique a0 (sizes a0).1 h s Z V (by omega) (by omega) w q
def Limit (f : ℕ → Sample n) (E W : Finset ℕ) (r : ℕ → ℕ → ℕ) :=
  ∀ m∈E,∀ U : Finset ℕ, wide n U → ∀ lo, ∀ I⊆range (m+1),∀ Y⊆W,
  (∀ i∈I,∃ z∈lot (f i),HitsBox n U lo z) →
  (∀ x∈Y,∃ i∈E,∃ j b,HitsBox n U lo (out (atRow (F f i) (r x i)) j b)) →
  I.card + Y.card ≤ 121
theorem one (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (s : E⊆range (count n)) (p : ∀ i∈E, real (F f i))
    (c : Complex f E W 0) (g : ∀ x∈W,RowsAt f x E (r x)) (l : Guarded f E W r) :
    Limit f E W r := by
  intro m M U h lo I sub Y y H G
  choose! z Z b using H
  choose! i u j d t using G
  have q (w) (w0 : w∈I) : w≤m := Nat.le_of_lt_succ (mem_range.mp (sub w0))
  have q0 (w) (w0 : w∈I) : w<count n := (q w w0).trans_lt (mem_range.mp (s M))
  let v := fun x => out (atRow (F f m) (r x m)) (j x) (d x)
  have ve (x) (X : x∈Y) : HitsBox n U lo (v x) := by
    unfold v
    rw [(g x (y X)).2 m M (i x) (u x X) (j x) (d x)]
    exact t x X
  have z0 (w) (w0 : w∈I) := StripPoolSample.inside a0 (o.1 _ (q0 w w0)).1 (Z w w0)
  have v0 (x) (X : x∈Y) := StripPoolFour.inside a0 (info (p m M) ((g x (y X)).1 m M).1 (j x)).1 (j x) (d x)
  choose! A b0 using fun w (h0 : w∈I) => code a0 (b w h0)
  choose! B v1 using fun x (h0 : x∈Y) => code a0 (ve x h0)
  have ai : Set.InjOn A ↑I := by
    intro w a1 k a2 e
    by_contra ne
    exact conflict a0 h (z0 w a1) (z0 k a2)
      (rich o w (q0 w a1) k (q0 k a2) ne _ (Z w a1) _ (Z k a2)) (b0 w a1) (b0 k a2) e
  have bi : Set.InjOn B ↑Y := by
    intro x X w R e
    by_contra ne
    have r0 := (g x (y X)).1 m M
    have r1 := (g w (y R)).1 m M
    exact conflict a0 h (v0 x X) (v0 w R)
      ((c x (y X) w (y R) ne m M m M _ r0.1 _ r1.1 r0.2.1 r1.2.1 _ _).1 _ _)
      (v1 x X) (v1 w R) e
  have ab : Disjoint (I.image A) (Y.image B) := by
    apply disjoint_left.mpr
    intro w X V
    obtain ⟨k,K,rfl⟩ := mem_image.mp X
    obtain ⟨x,R,e⟩ := mem_image.mp V
    exact conflict a0 h (z0 k K) (v0 x R)
      (l x (y R) m M (j x) (d x) k (q k K) _ (Z k K)) (b0 k K) (v1 x R) e.symm
  rw [←card_image_of_injOn ai,←card_image_of_injOn bi,←card_union_of_disjoint ab]
  exact (card_le_univ _).trans (by simp)
#print axioms one
end
end GuardLinkTopCount
