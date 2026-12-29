import GuardDualDistance

namespace ForestLateAutomatic
open GuardDualTable ForestGateFamily Classical Finset FloorVisits IslandPortGateDest
open CrossScale

theorem floor {x i m B : ℕ} (a : 2^m*B≤x) (l : i≤m) : B≤run x i := by
  have h := OddCharge.ordered x i
  unfold OddCharge.base OddCharge.top at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
  exact (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) l)).trans
    (a.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans h))

theorem window {n K L m : ℕ} (F : Data n) (a : 2^128≤n) (d : Ok F)
    (f : GuardDualLate.Far K L F) (e : m≤L)
    (b : 2^m*(2*(K*L))≤2^(height n-1)) {j l : Fin (n+1)} (h : F.h l+9≤F.h j)
    {t u : ℕ} (p : t≤m) (q : u≤m) :
    run (F.z j) t+L < run (F.v l) u ∨ run (F.v l) u+L < run (F.z j) t := by
  obtain ⟨r,s,_⟩ := IslandPortGateNormal.shape (n:=n) (by omega)
  have high {x y i : ℕ} (k : Fin (n+1)) (v : X F k≤x) (g : Landing (2^height n) x y i)
      (z : ℕ) (w : z≤m) : 2*(K*L)≤run y z := by
    obtain ⟨o,s0,_⟩ := d.2 k
    have low := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp s0).1)).2.1
    have ip : 0 < i := by
      by_contra! l0
      have d0 := g.1.trans_le g.2.1
      rw [Nat.eq_zero_of_le_zero l0,run] at d0
      exact (Nat.pow_lt_pow_right (by decide : 1<2)
        (show height n<F.h k by have := o.1; unfold height; omega)).not_ge (low.trans (v.trans d0))
    have hi := highSide g ip
    have eq : 2^(height n-1)*2 = 2^height n := by
      rw [← pow_succ,Nat.sub_add_cancel (show 1≤height n by omega)]
    exact floor (b.trans (by omega)) w
  have left := high j le_rfl (d.2 j).2.2.1
  have right := high l (Nat.le_succ _) (d.2 l).2.2.2.1
  apply GuardDualDistance.wide (show K*L≤run (F.z j) t by have := left t p; omega)
    (show K*L≤run (F.v l) u by have := right u q; omega)
  intro v
  apply f j l h
  exact ⟨t,p.trans e,u,q.trans e,
    fun i g => (Nat.mul_le_mul_left K (p.trans e)).trans (by have := left i (by omega); omega),
    fun i g => (Nat.mul_le_mul_left K (q.trans e)).trans (by have := right i (by omega); omega),v⟩

theorem auto {n K L : ℕ} (F : Data n) (a : 2^128≤n) (d : Ok F)
    (f : GuardDualLate.Far K L F) (b : 2^L*(2*(K*L))≤2^(height n-1))
    {j l : Fin (n+1)} (h : F.h l+9≤F.h j) {t u : ℕ} (p : t≤L) (q : u≤L) :
    run (F.z j) t+L < run (F.v l) u ∨ run (F.v l) u+L < run (F.z j) t :=
  window F a d f le_rfl b h p q

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateAutomatic.floor, #[`OddCharge.ordered]),
      (`ForestLateAutomatic.window, #[`ForestLateAutomatic.floor, `IslandPortGateDest.highSide,
        `GuardDualDistance.wide, `GuardDualLate.Far]),
      (`ForestLateAutomatic.auto, #[`ForestLateAutomatic.window])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLateAutomatic
