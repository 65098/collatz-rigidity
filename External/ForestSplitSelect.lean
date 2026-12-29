import ForestSplitFiber
import ForestSplitClock
import ForestSplitSpread

namespace ForestSplitSelect
open ForestGateFamily Finset CrossScale Clock24

theorem select {n u p m : ℕ} {A : Finset ℕ} {f : ℕ → ℕ} (h:2^128≤n)
    (B:2^(height n/3-87*height n/1000000)<A.card)
    (I:Set.InjOn (fun y=>y%2^(height n/3)) A) (M:∀ y∈A,odds y (height n/3)=m)
    (P : ∀ x∈A,x%2^(height n/3)=f x%2^(height n/3))
    (S : ∀ x∈A,∀ y∈A,x+f y=y+f x)
    (D : ∀ x∈A,0<(ForestOddDistance.diff x (f x) u p).card)
    (L : ∀ x∈A,odds x u=p ∧ odds (f x) u=p)
    (N : ∀ x∈A,x%2^(35*height n/100)≠f x%2^(35*height n/100)) :
    ∃ d, height n/3≤d ∧ d<35*height n/100 ∧ d<u ∧
      (∀ x∈A,x%2^d=f x%2^d ∧ run x d%2≠run (f x) d%2) ∧
      ∃ C⊆A,2^(height n/3-88*height n/1000000)<C.card ∧
      ∃ k,height n/10≤k ∧ (∀ x∈C,odds x d=k) ∧
        2^(8*height n/100)<(C.image fun x=>run x d).card := by
  have nz := card_pos.mp ((Nat.two_pow_pos _).trans B)
  obtain ⟨d,lo,du,R⟩ := ForestSplitClock.splitTime nz P S D L
  have hi : d<35*height n/100 := by
    by_contra! l
    obtain ⟨x,X⟩ := nz
    apply N x X
    rw [←Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 l),(R x X).1,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)]
  obtain ⟨size,t,_⟩ := ForestOddTight.scale h
  unfold IslandPortRatioFutureScale.E at size t
  let F : ℕ → Fin (d+1) := fun x => ⟨odds x d,Nat.lt_succ_of_le (ForestGateFiber.oddCount ..)⟩
  have price : Fintype.card (Fin (d+1))*2^(height n/3-88*height n/1000000)<A.card := by
    rw [Fintype.card_fin]
    apply lt_of_le_of_lt _ B
    apply le_trans (Nat.mul_le_mul_right _ ((show d+1≤5*height n+1 by omega).trans t))
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨C,s,b,g⟩ := IslandPortRatioFutureSync.pigeon F price
  obtain ⟨x,X⟩ := card_pos.mp ((Nat.two_pow_pos _).trans b)
  have eq (y) (Y : y∈C) : odds y d=odds x d := congrArg Fin.val (g y Y x X)
  have k : height n/10≤odds x d := by
    have := ForestSplitSpread.lower h B I M
    have e := ChargeLanding.splitOdds x (height n/3) (d-height n/3)
    rw [Nat.add_sub_of_le lo,M x (s X)] at e
    omega
  refine ⟨d,lo,hi,du,R,C,s,b,odds x d,k,eq,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(d-odds x d))
  apply lt_of_lt_of_le _ (ForestSplitFiber.card eq)
  rw [←pow_add]
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) b

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSplitSelect.select, #[`ForestSplitClock.splitTime,`ForestOddTight.scale,
        `IslandPortRatioFutureSync.pigeon,`ForestSplitSpread.lower,`ForestSplitFiber.card])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestSplitSelect
