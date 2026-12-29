import ForestBranchDepth
import ForestBranchCount
import ForestBranchMod

namespace ForestBranchResult
open ForestBranchFrame ForestBranchCount ForestBranchResidue
open ForestGateFamily ForestOddTight Clock24 CrossScale GateTest Filter FloorVisits Finset
open ForestRectEnergy ForestRectStrip ForestDeltaError

def Budget (n : ℕ) :=
  let r := height n/3
  let a := gate n
  ∃ i<2^r,∃ j<2^r,2^(r-44*height n/1000000)≤Nat.dist i j ∧
    2^(15*height n/100)≤Nat.dist (run i r) (run j r) ∧
    ∃ k≤r,r≤2*k+height n/25 ∧ odds i r=k ∧ odds j r=k ∧
    ∃ t≥53*height n/100,a+7*height n/100≤t ∧ r+t≤5*height n ∧ ∃ p≤t,
    ∃ e<2^(90*height n/1000000),100*height n<e ∧ ∃ z:ℕ,e≤16*z ∧
      let h := (3:ℤ)^p*((run i r:ℤ)-run j r)
      let c := (2:ℤ)^t*z-3^(p+k)*(e:ℤ)
      let V := boxes (allowed t p) h c
      h≠0 ∧ c≠0 ∧ c≠h ∧ c≠ -h ∧
      let F := start t p h c
      distinct a (t-1) F≤V.card ∧
      ∀ j≤a,2^(a-181*height n/1000000)<distinct j (t-1) F*2^(a-j)

theorem budget {n : ℕ} (H:2^128≤n) (g:ForestRectResult.Budget n) : Budget n := by
  obtain ⟨i,I,b,J,D,E,k,K,L,Oi,Ob,t,T,G,U,p,P,e,w,v,z,Z,N,M,R,S,_,_,W,B,_,A⟩ := g
  let a := gate n
  let x := run i (height n/3)
  let h := (3:ℤ)^p*((x:ℤ)-run b (height n/3))
  let c := (2:ℤ)^t*z-3^(p+k)*(e:ℤ)
  let F := start t p h c
  have room : a≤t := by unfold a;omega
  have size := (scale H).1
  unfold IslandPortRatioFutureScale.E at size
  have d : a≤t-1 := by unfold a;omega
  have lower : W.card≤(residues a (t-1) F).card := by
    apply card_le_card_of_injOn (fun q => err (x+3^k*q) t p%(2:ℤ)^a)
    · intro q Q
      apply mem_image.mpr
      refine ⟨err (x+3^k*q) t p,?_,rfl⟩
      unfold F
      rw [ForestBranchFrame.init]
      exact (A q Q).2
    intro q Q v V eq
    exact ForestBranchMod.different room ((Nat.le_add_right q e).trans_lt (A q Q).1)
      ((Nat.le_add_right v e).trans_lt (A v V).1) eq
  refine ⟨i,I,b,J,D,E,k,K,L,Oi,Ob,t,T,G,U,p,P,e,w,v,z,Z,N,M,R,S,?_,?_⟩
  · rw [exactCount d]
    have r : (residues a (t-1) F).card≤(solutions (t-1) F).card := card_image_le
    unfold F at r
    rw [ForestBranchFrame.init] at r
    exact r
  intro j l
  rw [exactCount (l.trans d)]
  exact B.trans_le (lower.trans (ForestBranchDepth.depth l F))

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Budget n :=
  (ForestRectResult.forced bad).mono fun _ h => ⟨h.1,budget h.1 h.2⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchResult.budget, #[`ForestOddTight.scale,`ForestBranchMod.different,`ForestBranchFrame.init,`ForestBranchCount.exactCount,`ForestBranchDepth.depth]),
      (`ForestBranchResult.forced, #[`ForestRectResult.forced,`ForestBranchResult.budget])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchResult
