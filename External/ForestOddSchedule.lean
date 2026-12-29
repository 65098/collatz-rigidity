import ForestOddSegment
import ForestOddStack
namespace ForestOddSchedule
open ForestOddStack ForestGateFamily CrossScale Clock24 FloorVisits

def Event (n b x t i j : ℕ) :=
  let B := b+i*stride n
  let C := b+(i+1)*stride n
  ∃ p y w s, p≤j ∧ j<p+w ∧ p+w≤t ∧ run x p<y ∧
    Landing (2^B) (run x p) (run x (p+w)) w ∧ Landing (2^B) y (run x (p+w)) w ∧
    odds (run x p) w=odds y w ∧ C-(B+300*height n/1000000)≤s ∧ p+s<j ∧
    odds x j=odds x p+odds y s ∧ run y s%2=1 ∧ run x j%2=1 ∧
    2^B<run x j ∧ run x j<2^(B+300*height n/1000000)

theorem shift {n b x t i j p : ℕ} (h : Event n b (run x p) t i j) :
    Event n b x (p+t) i (p+j) := by
  obtain ⟨v,y,w,s,l,r,m,u,L,R,e,g,a,o,f,d,z,k⟩ := h
  refine ⟨p+v,y,w,s,by omega,by omega,by omega,?_,?_,?_,?_,g,by omega,?_,f,?_,?_,?_⟩
  · rw [shifted];exact u
  · rw [Nat.add_assoc,shifted,shifted x p (v+w)];exact L
  · rw [Nat.add_assoc,shifted];exact R
  · rw [shifted];exact e
  · rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds,o,Nat.add_assoc]
  · rw [shifted];exact d
  · rw [shifted];exact z
  · rw [shifted];exact k

open Lean in
run_cmd do
  let n := `ForestOddSchedule.shift
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddSchedule.Event,`ChargeLanding.splitOdds,`Clock24.shifted] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddSchedule
