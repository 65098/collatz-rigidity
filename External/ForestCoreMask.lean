import ForestCoreRatio
import ForestCoreSync
import IslandPortRatioCover

namespace ForestCoreMask
open ForestCoreRatio ForestDualGate ForestGateFamily GuardDualTable GuardDualSync
open IslandPortRatioCover StripGateDual FloorVisits CrossScale Clock24 Finset Classical

def N (n : ℕ) := 2^(bits n-5)
def Q (n : ℕ) := 6*(n+2)^6
variable {n : ℕ}

theorem scale (a : 2^128≤n) : 4≤N n ∧ 2^cut n * (2*N n) = 2^height n := by
  obtain ⟨p,t,_⟩ := IslandPortGateNormal.shape (n:=n) (by omega)
  have b : 7 ≤ bits n ∧ bits n ≤ height n := by
    unfold bits IslandPortGateNormal.lower;omega
  unfold N
  refine ⟨Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤bits n-5),?_⟩
  rw [← pow_succ',← pow_add,show cut n+(bits n-5+1)=height n by unfold ForestCoreRatio.cut;omega]

theorem hit {D : Data n} (a : 2^128≤n) (d : Ok D) (j : Fin (n+1)) :
    D.z j ∈ mask (N n) (cut n) (Q n) ∨ D.v j ∈ mask (N n) (cut n) (Q n) := by
  obtain ⟨b,s,f,g,i,t,c,k⟩ := d.2 j
  obtain ⟨huge,eq⟩ := scale a
  have l := (mem_filter.mp (edgeOf (mem_filter.mp s).1)).2.1
  have r : height n < D.h j := by have := b.1; unfold height; omega
  have lo {x z m : ℕ} (w : 2^(D.h j)≤x) (u : Landing (2^height n) x z m) :
      2^cut n*N n≤z := by
    have hi : 2^height n<2*z := by
      apply IslandPortGateDest.highSide u
      by_contra! e
      have q := u.1.trans_le u.2.1
      rw [Nat.eq_zero_of_le_zero e,run] at q
      exact (Nat.pow_lt_pow_right (by decide : 1<2) r).not_ge (w.trans q)
    rw [← eq,mul_left_comm] at hi
    omega
  have z0 := lo l f
  have v0 := lo (l.trans (Nat.le_succ _)) g
  have z1 := f.2.1.trans eq.ge
  have v1 := g.2.1.trans eq.ge
  have m := Nat.mul_le_mul_left 6 b.2
  have o0 : o D j ≤ Q n := (ForestGateFiber.oddCount _ _).trans (i.trans m)
  have p0 : p D j ≤ Q n := (ForestGateFiber.oddCount _ _).trans (t.trans m)
  obtain ⟨u,v⟩ := directions a d j
  rcases le_total (o D j) (p D j) with e|e
  · exact cover huge z0 z1 v0 v1 ((Nat.sub_le _ _).trans p0) (u e) (fun h => k (h.mp c))
  exact (cover huge v0 v1 z0 z1 ((Nat.sub_le _ _).trans o0) (v e) (fun h => k (h.mpr c))).symm

theorem bound {S : Finset ℕ} {D : ℕ → Data n} (a : 2^128≤n) (h : ∀ i∈S, Ok (D i))
    (sep : ∀ i∈S, ∀ k∈S, i≠k → apart (D i) (D k)) :
    S.card ≤ 2*(mask (N n) (cut n) (Q n)).card := by
  let A := mask (N n) (cut n) (Q n)
  let L := S.filter fun i => (D i).z 0 ∈ A
  let R := S.filter fun i => (D i).v 0 ∈ A
  have sub : S ⊆ L ∪ R := by
    intro i u
    rcases hit a (h i u) 0 with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨u,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨u,e⟩)
  rw [two_mul]
  apply (card_le_card sub).trans
  apply (card_union_le L R).trans
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (fun i => (D i).z 0) (fun _ m => (mem_filter.mp m).2)
    intro i u k w e
    by_contra ne
    exact (sep i (mem_filter.mp u).1 k (mem_filter.mp w).1 ne 0 0).1
      (congrArg (IslandPortGateDest.dest n) e)
  apply card_le_card_of_injOn (fun i => (D i).v 0) (fun _ m => (mem_filter.mp m).2)
  intro i u k w e
  by_contra ne
  exact (sep i (mem_filter.mp u).1 k (mem_filter.mp w).1 ne 0 0).2.2 e

theorem matrix {S : Finset ℕ} {D : ℕ → Data n} (a : 2^128≤n) (m : Matrix S D) :
    S.card ≤ 2*(mask (N n) (cut n) (Q n)).card := bound a m.1 m.2.2

open Filter GateTest ForestDualTriple

theorem sharp {S : Finset ℕ} {D : ℕ → Data n} (a : 2^128≤n) (h : ∀ i∈S, Ok (D i))
    (sep : ∀ i∈S, ∀ k∈S, i≠k → apart (D i) (D k)) :
    S.card ≤ (mask (N n) (cut n) (Q n)).card := by
  let A := mask (N n) (cut n) (Q n)
  let pick := fun i => if (D i).z 0 ∈ A then (D i).z 0 else (D i).v 0
  apply card_le_card_of_injOn pick
  · intro i u
    unfold pick
    split
    next g => exact g
    next g => exact (hit a (h i u) 0).resolve_left g
  intro i u k w e
  by_contra ne
  obtain ⟨z,_,v⟩ := sep i u k w ne 0 0
  obtain ⟨_,_,_,_,_,_,l,r⟩ := (h i u).2 0
  obtain ⟨_,_,_,_,_,_,f,g⟩ := (h k w).2 0
  unfold pick at e
  split at e <;> split at e
  · exact z (congrArg (IslandPortGateDest.dest n) e)
  · exact g (e ▸ l)
  · exact r (e.symm ▸ f)
  exact v e

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, groups n ≤ (mask (N n) (cut n) (Q n)).card := by
  apply ((ForestDualTriple.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨t,a⟩
  obtain ⟨D,h,s⟩ := GuardDualTable.table t
  have b := sharp (S:=range (groups n)) (D:=D) a
    (fun i u => h i (mem_range.mp u)) (fun i u k w => s i (mem_range.mp u) k (mem_range.mp w))
  rwa [card_range] at b

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreMask.scale, #[`IslandPortGateNormal.shape]),
      (`ForestCoreMask.hit, #[`ForestCoreRatio.directions, `IslandPortRatioCover.cover]),
      (`ForestCoreMask.bound, #[`ForestCoreMask.hit, `GuardDualTable.apart]),
      (`ForestCoreMask.matrix, #[`ForestCoreMask.bound]),
      (`ForestCoreMask.sharp, #[`ForestCoreMask.hit, `Finset.card_le_card_of_injOn]),
      (`ForestCoreMask.forced, #[`ForestCoreMask.sharp, `GuardDualTable.table, `ForestDualTriple.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestCoreMask
