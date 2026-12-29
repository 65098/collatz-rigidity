import Proofs.JointPair
import CycleArms
import FastChain

namespace JointMismatch
open CrossScale Clock24 TimelyJoint JointPair CycleArms FloorVisits PairDelay

def Kept (d j J k h0 T i v : Nat) :=
  Mismatch (2^d+i) (2^d+v) ∧ ¬Bad d j J k h0 T i v ∧ ¬Bad d j J k h0 T v i

theorem strong {d j J k h0 T i v : Nat} (low : h0≤j) (p : Kept d j J k h0 T i v) :
    Strong (fun _ => True) d j J k 1 h0 T (fun _ => 2^d+v) i ∧
    Strong (fun _ => True) d j J k 1 h0 T (fun _ => 2^d+i) v :=
  ⟨strongOfNotBad low trivial p.2.1, strongOfNotBad low trivial p.2.2⟩

theorem reduce {d j J k h0 T i v : Nat} (low : h0≤j) (p : Kept d j J k h0 T i v) :
    ∃ z w t s, t≤T ∧ s≤T ∧ Landing (2^j) (2^d+i) z t ∧ Landing (2^j) (2^d+v) w s ∧
      Mismatch (run z (9*k)) (run w (9*k)) := by
  obtain ⟨_,z,w,t,s,ht,hs,a,b,c,e,_,_⟩ := TimedPair.transfer (d:=d) (k:=k) (T:=T) (i:=i) (v:=v)
    low (fun y => p.2.1 (.inl y)) (fun y => p.2.2 (.inl y))
  have u : run (2^d+i) (t+9*k) = run z (9*k) := by rw [shifted,a.1]
  have r : run (2^d+v) (s+9*k) = run w (9*k) := by rw [shifted,b.1]
  have m := PairCycle.shiftValues u r (by rw [←u]; exact PairCycle.clearIff.mp c)
    (by rw [←r]; exact PairCycle.clearIff.mp e) (fun x y => x≠y)
  exact ⟨z,w,t,s,ht,hs,a,b,m.mp p.1⟩

end JointMismatch
