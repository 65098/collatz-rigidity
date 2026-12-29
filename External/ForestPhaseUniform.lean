import ForestPhaseResult

namespace ForestPhaseUniform
open ForestOddTight ForestGateFamily IslandPortRatioFutureScale

theorem price {n : ℕ} (h : 2^128≤n) :
    8*(2^(height n/3)*2^(gate n-42*height n/1000000)+
    (2^gate n+1)*2^(height n/3-42*height n/1000000))<
    2^(height n/3+gate n-41*height n/1000000) := by
  have b := (scale h).1
  have d : 8≤E n := by unfold E; omega
  let e := height n/3+gate n-42*height n/1000000
  have A : height n/3+(gate n-42*height n/1000000)=e := by
    unfold e gate IslandPortRatioRelayTop.top
    omega
  have B : gate n+(height n/3-42*height n/1000000)=e := by unfold e; omega
  have C : 2^gate n+1 ≤ 2^gate n+2^gate n := Nat.add_le_add_left (Nat.two_pow_pos _) _
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.add_le_add_left (Nat.mul_le_mul_right _ C) _))
  rw [add_mul, ←pow_add, A, ←pow_add, B]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (n:=2) (by decide) (show e+5≤height n/3+gate n-41*height n/1000000 by unfold e; omega))
  rw [pow_add]
  have := Nat.two_pow_pos e
  omega

open CrossScale FloorVisits Clock24

theorem uniform {n u p : ℕ} {W:Finset ℕ} (h:2^128≤n) (T:u≤5*height n) (U:height n/3≤u)
    (L:∀ x∈W,Landing (2^gate n) x (run x u) u ∧ odds x u=p)
    (H:∀ x∈W,x≤2^(IslandPortRatioRelayTop.top n))
    (B:2^(height n/3+gate n-40*height n/1000000)<2*W.card) :
    ∃ A⊆W,2^(height n/3+gate n-41*height n/1000000)<A.card ∧ ∃ Q:ℕ→ℕ,∃ k,∀ x∈A,x/2^(height n/3)=Q (run x u) ∧ odds x (height n/3)=k ∧
      2^(gate n-42*height n/1000000)≤(A.filter fun y=>y%2^(height n/3)=x%2^(height n/3)).card ∧
      2^(height n/3-42*height n/1000000)≤(A.filter fun y=>run y u=run x u).card := by
  obtain ⟨V,I,v,Q,q⟩ := ForestPhaseBlock.block h T U L H
  let m := height n/3
  let F : ℕ → Fin (m+1) := fun y => ⟨odds y m,Nat.lt_succ_of_le (ForestGateFiber.oddCount ..)⟩
  have fee : Fintype.card (Fin (m+1))*2^(height n/3+gate n-41*height n/1000000+1)<V.card := by
    obtain ⟨a,u,_⟩ := scale h
    have e : 8≤E n := by unfold E;omega
    rw [Fintype.card_fin]
    apply Nat.lt_of_mul_lt_mul_left (a:=2^2)
    apply lt_of_le_of_lt _ (show 2^(height n/3+gate n-40*height n/1000000)<2^2*V.card by omega)
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((show m+1≤5*height n+1 by unfold m;omega).trans u)))
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨S,s,b,g⟩ := IslandPortRatioFutureSync.pigeon F fee
  obtain ⟨y,Y⟩ := Finset.card_pos.mp ((Nat.two_pow_pos _).trans b)
  rw [pow_succ] at b
  have big := price h
  have high (x) (X : x∈S) : run x u<2^gate n+1 := Nat.lt_succ_of_le (L x (I (s X))).1.2.1
  obtain ⟨A,J,c,D⟩ := ForestOddCore.core (V:=S) (fun x => x%2^(height n/3)) (fun x => run x u)
    (2^(height n/3)) (2^gate n+1) (2^(gate n-42*height n/1000000))
    (2^(height n/3-42*height n/1000000)) (fun x _ => Nat.mod_lt _ (Nat.two_pow_pos _)) high (by omega)
  exact ⟨A,(J.trans s).trans I,by omega,Q,odds y m,fun x X =>
    ⟨q x (s (J X)),congrArg Fin.val (g x (J X) y Y),D x X⟩⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseUniform.price, #[`ForestOddTight.scale]),
      (`ForestPhaseUniform.uniform, #[`ForestPhaseUniform.price,`ForestPhaseBlock.block,
        `IslandPortRatioFutureSync.pigeon,`ForestOddCore.core])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseUniform
