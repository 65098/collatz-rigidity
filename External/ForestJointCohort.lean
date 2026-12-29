import ForestCommonFan
import ForestMultiSync
import IslandPortRatioTicks
import GuardLinkFiber

namespace ForestJointCohort
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost GuardLinkCohort
open ForestCommonFan GuardLinkRestart IslandPortRatioTicks Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}

theorem joint (a : 2^128≤n) (l : F.h k<F.h r) (b : F.h r<F.h j) (d : Ok F)
    (w : StripRichRect.Box F j r k L R)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) {t m s : ℕ}
    (p : 1<N n) (u : (used R D).card≤2^t*(N n-1))
    (pos : 0<m) (lim : m*2≤N n-1)
    (room : cost n^(2*m)*s*2^(1+m*(t+1))<R.card) :
    ∃ E⊆used R D, E.card=m ∧ ∃ V⊆hard F r k D R t,
      R.card≤V.card*2^(1+m*(t+1)) ∧
      (ticks D V (F.h k) (F.h r)).card≤n/4+(1+m*(t+1)) ∧
      ∃ W⊆V, s<W.card ∧ ∃ i : ℕ → ℕ → ℕ, ∀ y∈E,
        (∀ v∈V, i y v∈(D v).S ∧ i y v≠(D v).i ∧ low (D v) (i y v)=y) ∧
        (∀ v∈V,∀ o∈V, GuardLinkFiber.seen (D v) (i y v)=GuardLinkFiber.seen (D o) (i y o)) ∧
        ∀ c≤1, Sync (depth n (F.h k)) c D (i y) W := by
  obtain ⟨E,e,x,V,v,r,g,q⟩ := (ForestCommonFan.joint a l d w h p u).2 m pos lim
  have sub : V⊆R := v.trans sdiff_subset
  have pick (y) (t : y∈E) (o) (f : o∈V) :
      ∃ i∈(D o).S, i≠(D o).i ∧ low (D o) i=y := by
    obtain ⟨i,z,eq⟩ := mem_image.mp (g o f t)
    exact ⟨i,(mem_erase.mp z).2,(mem_erase.mp z).1,eq⟩
  choose! i hi using pick
  have sz : cost n^(2*E.card)*s<V.card := by
    rw [x]
    exact Nat.lt_of_mul_lt_mul_right (room.trans_le r)
  obtain ⟨W,f,y,c⟩ := ForestMultiSync.extract (i:=i) a l (fun o t => h o (sub t))
    (fun z t o v => ⟨(hi z t o v).1,(hi z t o v).2.2⟩) sz
  refine ⟨E,e,x,V,v,r,q _ (best l.le),W,f,y,i,fun z t => ⟨hi z t,?_,c z t⟩⟩
  intro o t1 o' t2
  exact GuardLinkFiber.same (by omega) l b (h o (sub t1)) (h o' (sub t2))
    (hi z t o t1).1 (hi z t o' t2).1 ((hi z t o t1).2.2.trans (hi z t o' t2).2.2.symm)
end
open Lean in
run_cmd do
  let n := `ForestJointCohort.joint
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestCommonFan.joint, `ForestMultiSync.extract, `IslandPortRatioTicks.best, `GuardLinkFiber.same] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestJointCohort
