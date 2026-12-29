import ForestDenseCount
import ForestCommonMany
import ForestLocalScarcity
import IslandPortRatioRich
namespace ForestCommonFan
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost ForestLocalScarcity
open ForestPivotPacking IslandPortRatioHalve Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}

def other (P : Port n) := (P.S.erase P.i).image (low P)
def hard (F : Data n) (r k : Fin (n+1)) (D : ℕ → Port n) (R : Finset ℕ) (t : ℕ) :=
  R \ cheap F r k D R (R.card/2^(t+2))

theorem size (h : ∀ v∈R, Chosen F j r k L R z v (D v)) {v} (p : v∈R) :
    other (D v) ⊆ used R D ∧ N n-1≤(other (D v)).card := by
  refine ⟨fun y u => mem_biUnion.mpr ⟨v,p,u⟩,?_⟩
  have g := h v p
  have m := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 (D v).c (D v).c).2
  unfold other low
  rw [card_image_of_injOn (m.mono (coe_subset.mpr (erase_subset _ _))),card_erase_of_mem g.2.1]
  exact Nat.sub_le_sub_right g.1.1.1.2.2 _

theorem joint (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (w : StripRichRect.Box F j r k L R)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) {t : ℕ}
    (p : 1<N n) (u : (used R D).card≤2^t*(N n-1)) :
    let A := hard F r k D R t
    N n-1 ≤ 2*((used R D).filter fun y => R.card/2^(t+2) <
      (A.filter fun v => y∈other (D v)).card).card ∧
    ∀ m : ℕ, 0<m → m*2≤N n-1 → ∃ E⊆used R D, E.card=m ∧ ∃ W⊆A,
      R.card≤W.card*2^(1+m*(t+1)) ∧ (∀ v∈W,E⊆other (D v)) ∧
      ∀ G, Route D W (F.h k) (F.h r) G → G≤n/4+(1+m*(t+1)) := by
  intro A
  have c := scarce a l d h p u (R.card/2^(t+2))
  have s : A⊆R := sdiff_subset
  have f : R.card≤A.card+2^t*(R.card/2^(t+2)) :=
    (card_le_card_sdiff_add_card (s:=R) (t:=cheap F r k D R (R.card/2^(t+2)))).trans
      (Nat.add_le_add_left c _)
  have pos := (Nat.two_pow_pos _).trans_le w.2.2.2.1
  have g := fun v (b : v∈A) => size h (s b)
  refine ⟨ForestDenseCount.many R A (used R D) (fun v => other (D v)) _ t pos s f u g,?_⟩
  intro m hm b
  have r0 : R.card≤A.card*2 := by
    have q : 4*(2^t*(R.card/2^(t+2)))≤R.card := by
      convert Nat.div_mul_le_self R.card (2^(t+2)) using 1
      rw [pow_add 2 t 2];ring
    omega
  obtain ⟨E,e,o,W,j0,b0,m0⟩ := ForestCommonMany.many A (used R D) (fun v => other (D v))
    (N n-1) t m (by omega) b (by omega) u g
  have r1 : R.card≤W.card*2^(1+m*(t+1)) := by
    apply r0.trans
    rw [pow_add 2 1, pow_one, mul_comm 2, ← mul_assoc]
    exact Nat.mul_le_mul_right _ b0
  refine ⟨E,e,o,W,j0,r1,m0,?_⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<E.card by omega)
  intro G path
  apply IslandPortRatioRich.ceiling a l w (fun v b => h v (s (j0 b))) r1 (y:=y) _ path
  intro v c
  exact image_subset_image (erase_subset _ _) (m0 v c hy)
end
open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestCommonFan.size, #[`ForestCoreSync.matching]),
      (`ForestCommonFan.joint, #[`ForestCommonFan.size, `ForestDenseCount.many,
        `ForestCommonMany.many, `ForestLocalScarcity.scarce, `IslandPortRatioRich.ceiling])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestCommonFan
