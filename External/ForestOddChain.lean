import ForestOddSegment
import ForestOddStack

namespace ForestOddChain
open ForestGateFamily GuardDualTable ForestOddSegment ForestOddStack
open IslandPortRatioRelayDrop IslandPortRatioRelayMatch

inductive Chain (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | zero (b x) : Chain n 0 b x x
  | push {m b x y z} (tail : Chain n m b y z)
      (step : Piece n (b+m*stride n) (b+(m+1)*stride n) x y) :
      Chain n (m+1) b x z

theorem stack {n m b x z : ℕ} (h : Chain n m b x z) : Stack n m b x z := by
  induction h with
  | zero b x => exact .zero b x
  | push _ step ih =>
    obtain ⟨_,t,_,_,L,_,_,_,j,_,_,l,_,p,_,_,u,_⟩ := step
    exact .push ih ⟨t,L,j,l,p,u⟩

theorem build {n b i : ℕ} {D : ℕ → Data n} {U : Finset ℕ}
    (h : 2^128≤n) (rows : ForestOddResult.RankedRows D U) (I : i∈U)
    (l : stop n≤b) (m : ℕ) (v : b+m*stride n≤IslandPortRatioRelayTop.top n)
    (j : Fin (n+1)) (d : Bool) :
    ∃ x∈U,Chain n m b (mark (b+m*stride n) (D x) j d) (mark b (D i) j d) := by
  induction m with
  | zero => exact ⟨i,I,by simpa using Chain.zero (n:=n) b (mark b (D i) j d)⟩
  | succ m ih =>
    have gap : b+m*stride n+300*height n/1000000≤b+(m+1)*stride n := by
      rw [Nat.succ_mul m (stride n),←add_assoc]
      exact Nat.add_le_add_left (show 300*height n/1000000≤stride n by unfold stride;omega) _
    obtain ⟨y,Y,H⟩ := ih (by omega)
    obtain ⟨x,X,P⟩ := piece h rows Y (by omega) gap v j d
    exact ⟨x,X,.push H P⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddChain.stack, #[`ForestOddChain.Chain.rec,`ForestOddStack.Stack.push]),
      (`ForestOddChain.build, #[`ForestOddSegment.piece,`ForestOddChain.Chain.push])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddChain
