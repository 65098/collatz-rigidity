import ForestOddRigid

namespace ForestOddPost
open ForestGateFamily Finset Clock24 CrossScale

theorem post {n : ℕ} {C : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3-86*height n/1000000)<C.card) (f : ℕ → ℕ)
    (P : ∀ y∈C,y%2^(height n/3)=f y%2^(height n/3))
    (S : ∀ y∈C,∀ w∈C,y+f w=w+f y) :
    ∃ A⊆C,2^(height n/3-87*height n/1000000)<A.card ∧ ∃ p,
      (∀ y∈A,odds y (height n/3)=p ∧ odds (f y) (height n/3)=p) ∧
      ∀ y∈A,∀ w∈A,run y (height n/3)+run (f w) (height n/3)=
        run w (height n/3)+run (f y) (height n/3) := by
  let m := height n/3
  let F : ℕ → Fin (m+1) := fun y => ⟨odds y m,Nat.lt_succ_of_le (ForestGateFiber.oddCount ..)⟩
  have fee : Fintype.card (Fin (m+1))*2^(m-87*height n/1000000)<C.card := by
    obtain ⟨a,u,_⟩ := ForestOddTight.scale h
    unfold IslandPortRatioFutureScale.E at a u
    rw [Fintype.card_fin]
    apply lt_of_le_of_lt _ B
    apply le_trans (Nat.mul_le_mul_right _ ((show m+1≤5*height n+1 by unfold m;omega).trans u))
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold m;omega)
  obtain ⟨A,v,b,g⟩ := IslandPortRatioFutureSync.pigeon F fee
  obtain ⟨x,X⟩ := card_pos.mp ((Nat.two_pow_pos _).trans b)
  let p := odds x m
  have step (y) (Y : y∈A) :
      (odds y m=p ∧ odds (f y) m=p) ∧
      run y m=run (y%2^m) m+3^p*(y/2^m) ∧
      run (f y) m=run (y%2^m) m+3^p*(f y/2^m) := by
    have a : odds y m=p := congrArg Fin.val (g y Y x X)
    have l := DeepFork.shadow (y%2^m) (y/2^m) m
    have r := DeepFork.shadow (y%2^m) (f y/2^m) m
    have z := Nat.mod_add_div (f y) (2^m)
    rw [←P y (v Y)] at z
    rw [Nat.mod_add_div,a] at l
    rw [z,←l.1] at r
    exact ⟨⟨a,r.1⟩,by rw [l.2,l.1],r.2⟩
  refine ⟨A,v,b,p,fun y Y => (step y Y).1,?_⟩
  intro y Y w W
  have eq : y/2^m+f w/2^m=w/2^m+f y/2^m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m)
    rw [mul_add,mul_add]
    have a := Nat.mod_add_div y (2^m)
    have b := Nat.mod_add_div w (2^m)
    have c := Nat.mod_add_div (f y) (2^m)
    have d := Nat.mod_add_div (f w) (2^m)
    rw [←P y (v Y)] at c
    rw [←P w (v W)] at d
    have := S y (v Y) w (v W)
    unfold m at a b c d ⊢;omega
  rw [(step y Y).2.1,(step w W).2.2,(step w W).2.1,(step y Y).2.2]
  linarith only [congrArg (fun z => 3^p*z) eq]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddPost.post, #[`ForestOddTight.scale,`IslandPortRatioFutureSync.pigeon,
        `DeepFork.shadow,`Nat.mod_add_div])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddPost
