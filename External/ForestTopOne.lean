import ForestTopScale
import StripPoolFour
namespace ForestTopOne
open StripPoolFour
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open IslandPortRatioOrdered StripPoolVisit StripPoolDynamic GuardDualTable Filter GateTest
noncomputable section
variable {n a x z v : ℕ} {f : ℕ → Sample n} {W E U I Y : Finset ℕ}
  {r : ℕ → ℕ → ℕ}
theorem apart (a0 : 2^128≤n) (h : Narrow n U) (Z : z∈shell n) (V : v∈shell n)
    (s : Strong n z v) (b : Hits n U z a) (c : Hits n U v a) :
    (lo : z+rad n<2^height n) → (hi : v+rad n<2^height n) → False := by
  intro lo hi
  obtain ⟨x,t,l,L,g,k,e⟩ := b
  obtain ⟨y,u,m,R,w,q,d⟩ := c
  exact ForestTopScale.exclude a0 s Z V L R g w (e.trans d.symm) lo hi (h _ k _ q)

def Limit (f : ℕ → Sample n) (E W : Finset ℕ) (r : ℕ → ℕ → ℕ) :=
  ∀ m∈E,∀ U : Finset ℕ, Narrow n U → ∀ a : ℕ, ∀ I⊆range (m+1),
  (∀ i∈I,∀ z∈lot (f i),z+rad n<2^height n) → ∀ Y⊆W,
  (∀ i∈I,∃ z∈lot (f i),Hits n U z a) →
  (∀ x∈Y,∃ i∈E,∃ j b,Hits n U (out (atRow (F f i) (r x i)) j b) a) →
  I.card + Y.card ≤ 1

theorem one (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (s : E⊆range (count n)) (p : ∀ i∈E, real (F f i))
    (c : Complex f E W 0) (g : ∀ x∈W,RowsAt f x E (r x)) (l : Guarded f E W r)
    (top : ∀ x∈W,∀ i∈E,∀ j b, out (atRow (F f i) (r x i)) j b + rad n < 2^height n) :
    Limit f E W r := by
  intro m M U h a I sub low Y y H G
  choose! z Z b using H
  choose! i u j d t using G
  have q (w) (w0 : w∈I) : w≤m := Nat.le_of_lt_succ (mem_range.mp (sub w0))
  have q0 (w) (w0 : w∈I) : w<count n := (q w w0).trans_lt (mem_range.mp (s M))
  let v := fun x => out (atRow (F f m) (r x m)) (j x) (d x)
  have ve (x) (X : x∈Y) : Hits n U (v x) a := by
    unfold v
    rw [(g x (y X)).2 m M (i x) (u x X) (j x) (d x)]
    exact t x X
  have z0 (w) (w0 : w∈I) := StripPoolSample.inside a0 (o.1 _ (q0 w w0)).1 (Z w w0)
  have v0 (x) (X : x∈Y) := StripPoolFour.inside a0 (info (p m M) ((g x (y X)).1 m M).1 (j x)).1 (j x) (d x)
  have z1 (w) (w0 : w∈I) := low w w0 _ (Z w w0)
  have v1 (x) (X : x∈Y) : v x+rad n<2^height n := top x (y X) m M (j x) (d x)
  let A := fun _ : ℕ => ()
  let B := fun _ : ℕ => ()
  have ai : Set.InjOn A ↑I := by
    intro w a1 k a2 e
    by_contra ne
    exact ForestTopOne.apart a0 h (z0 w a1) (z0 k a2)
      (rich o w (q0 w a1) k (q0 k a2) ne _ (Z w a1) _ (Z k a2)) (b w a1) (b k a2) (z1 w a1) (z1 k a2)
  have bi : Set.InjOn B ↑Y := by
    intro x X w R e
    by_contra ne
    have r0 := (g x (y X)).1 m M
    have r1 := (g w (y R)).1 m M
    exact ForestTopOne.apart a0 h (v0 x X) (v0 w R)
      ((c x (y X) w (y R) ne m M m M _ r0.1 _ r1.1 r0.2.1 r1.2.1 _ _).1 _ _)
      (ve x X) (ve w R) (v1 x X) (v1 w R)
  have ab : Disjoint (I.image A) (Y.image B) := by
    apply disjoint_left.mpr
    intro w X V
    obtain ⟨k,K,rfl⟩ := mem_image.mp X
    obtain ⟨x,R,e⟩ := mem_image.mp V
    exact ForestTopOne.apart a0 h (z0 k K) (v0 x R)
      (l x (y R) m M (j x) (d x) k (q k K) _ (Z k K)) (b k K) (ve x R) (z1 k K) (v1 x R)
  rw [←card_image_of_injOn ai,←card_image_of_injOn bi,←card_union_of_disjoint ab]
  exact (card_le_univ _).trans (by simp)
end
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTopOne.apart, #[`ForestTopScale.exclude]),
      (`ForestTopOne.one, #[`ForestTopOne.apart,`StripPoolFour.inside,`Finset.card_union_of_disjoint])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTopOne
