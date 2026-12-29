import PhaseTransfer
import OverlapShift
import ScaleVariance
import Proofs.Bridge
import Proofs.ClassMerge

namespace CollatzResearch
open CrossScale Clock24 WordCover HeightGain

theorem phaseClock (x d : Nat) :
    PhaseTransfer.run x d = run x d ∧ PhaseTransfer.count x d = odds x d := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [PhaseTransfer.run,PhaseTransfer.count,run,odds,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem reversedClock (x d : Nat) :
    ScaleVariance.run d x = run x d ∧ OverlapShift.run d x = run x d ∧
    ScaleVariance.odds d x = odds x d ∧ OverlapShift.cnt d x = odds x d := by
  induction d generalizing x with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨a,b,c,e⟩ := ih (T x)
    have u : run x (d+1)=run (T x) d := by rw [Nat.add_comm,shifted];rfl
    have v : odds x (d+1)=x%2+odds (T x) d := by
      rw [Nat.add_comm,ChargeLanding.splitOdds];simp [odds,run]
    rw [ScaleVariance.run,OverlapShift.run,ScaleVariance.odds,OverlapShift.cnt,u,v,
        show ScaleVariance.T x=T x by rfl,show OverlapShift.step x=T x by rfl,a,b,c,e]
    split <;> omega

theorem coveredConverges {S : Nat → Prop} {H d x : Nat} (h : Covered S H d x) :
    GateTest.Converges x := by
  obtain ⟨y,_,e,j,r,_⟩ := h
  apply (reach x d).mpr
  rw [e.1]
  exact (reach y d).mp ⟨j,r⟩

theorem coveredSafe {S : Nat → Prop} {H d x : Nat} (p : 2≤H)
    (h : Covered S H d x) : Safe H x ↔ Low H d x := by
  constructor
  · intro s i _
    exact ((ExitSieve.step H _ p).mp (frontAll p s i)).1
  · intro l
    obtain ⟨y,_,e,s⟩ := h
    have a : Safe H (run x d) := e.1.symm ▸ frontAll p s d
    clear e s
    induction d with
    | zero => exact a
    | succ d ih =>
      apply ih (fun i g => l i (by omega))
      exact back _ _ (l d (by omega)) a

end CollatzResearch
