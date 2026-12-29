import ForestPhaseBlock

namespace ForestPhaseCore
open ForestOddTight ForestGateFamily IslandPortRatioFutureScale

theorem price {n : ℕ} (h : 2^128≤n) :
    8*(2^(height n/3)*2^(gate n-41*height n/1000000)+
    (2^gate n+1)*2^(height n/3-41*height n/1000000))<
    2^(height n/3+gate n-40*height n/1000000) := by
  have b := (scale h).1
  have d : 8≤E n := by unfold E; omega
  let e := height n/3+gate n-41*height n/1000000
  have A : height n/3+(gate n-41*height n/1000000)=e := by
    unfold e gate IslandPortRatioRelayTop.top
    omega
  have B : gate n+(height n/3-41*height n/1000000)=e := by unfold e; omega
  have C : 2^gate n+1 ≤ 2^gate n+2^gate n := Nat.add_le_add_left (Nat.two_pow_pos _) _
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.add_le_add_left (Nat.mul_le_mul_right _ C) _))
  rw [add_mul, ←pow_add, A, ←pow_add, B]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (n:=2) (by decide) (show e+5≤height n/3+gate n-40*height n/1000000 by unfold e; omega))
  rw [pow_add]
  have := Nat.two_pow_pos e
  omega

open CrossScale FloorVisits Clock24

theorem core {n u p : ℕ} {W:Finset ℕ} (h:2^128≤n) (T:u≤5*height n) (U:height n/3≤u)
    (L:∀ x∈W,Landing (2^gate n) x (run x u) u ∧ odds x u=p)
    (H:∀ x∈W,x≤2^(IslandPortRatioRelayTop.top n))
    (B:2^(height n/3+gate n-40*height n/1000000)<2*W.card) :
    ∃ A⊆W,W.card<4*A.card ∧ ∃ Q:ℕ→ℕ,∀ x∈A,x/2^(height n/3)=Q (run x u) ∧
      2^(gate n-41*height n/1000000)≤(A.filter fun y=>y%2^(height n/3)=x%2^(height n/3)).card ∧
      2^(height n/3-41*height n/1000000)≤(A.filter fun y=>run y u=run x u).card := by
  obtain ⟨V,I,v,Q,q⟩ := ForestPhaseBlock.block h T U L H
  have big := (price h).trans B
  have high (x) (X : x∈V) : run x u<2^gate n+1 := Nat.lt_succ_of_le (L x (I X)).1.2.1
  obtain ⟨A,J,c,D⟩ := ForestOddCore.core (V:=V) (fun x => x%2^(height n/3)) (fun x => run x u)
    (2^(height n/3)) (2^gate n+1) (2^(gate n-41*height n/1000000))
    (2^(height n/3-41*height n/1000000)) (fun x _ => Nat.mod_lt _ (Nat.two_pow_pos _)) high (by omega)
  exact ⟨A,J.trans I,by omega,Q,fun x X => ⟨q x (J X),D x X⟩⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseCore.price, #[`ForestOddTight.scale]),
      (`ForestPhaseCore.core, #[`ForestPhaseCore.price,`ForestPhaseBlock.block,`ForestOddCore.core])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseCore
