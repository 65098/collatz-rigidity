import GuardLinkMergeBoth
namespace ForestSyncRoom
open ForestGateFamily GuardDualTable GuardLinkMergeArm GuardLinkMergeCode GuardLinkMergeRoom
open Finset Classical
theorem budget {n : ℕ} (a : 2^128≤n) (V : Finset ℕ)
    (h : StripPoolPolicy.count n*StripPoolPolicy.num n ≤ V.card+2^(987*height n/1000)+1) :
    (Fintype.card (Key n)+1)*2^(78*height n/1000)+2^(988*height n/1000)<V.card := by
  have g := (StripPoolRates.room a).1
  have w : 100000*((n+2)^6+1+(6*(n+2)+4)*(11*(n+1)))≤100001*(n+1)^6 := by
    have s : 10000000≤n := by omega
    clear a g h
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le s
    ring_nf;omega
  have e : fee n+78*height n/1000≤9885*height n/10000 := by
    have := Nat.pow_le_pow_left (by omega : n+1≤n+2) 6
    unfold fee width cut low height at *
    omega
  have p := Nat.mul_le_mul_right (2^(78*height n/1000)) (price n)
  rw [←pow_add] at p
  by_contra! r
  have m := p.trans (Nat.pow_le_pow_right (by decide : 0<2) e)
  have i : 2^(987*height n/1000)≤2^(9885*height n/10000) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  unfold StripPoolPolicy.count StripPoolPolicy.num at h
  rw [←pow_add] at h
  have k : 2^(9885*height n/10000+3) ≤ 2^(52*height n/1000+937*height n/1000) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add,show (2:ℕ)^3=8 by decide] at k
  have := Nat.two_pow_pos (9885*height n/10000)
  rw [add_mul,one_mul] at r
  have j : 2^(988*height n/1000)≤2^(9885*height n/10000) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have z : 2^(78*height n/1000)+1≤2^(9885*height n/10000) := by
    have y : 2^(78*height n/1000+1)≤2^(9885*height n/10000) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at y
    have := Nat.two_pow_pos (78*height n/1000)
    omega
  omega
open Lean in
run_cmd do
  let n := `ForestSyncRoom.budget
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolRates.room, ``price, ``fee, ``Key, `Nat.pow_le_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSyncRoom
