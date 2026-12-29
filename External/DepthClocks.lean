import StripLockGap

namespace DepthClocks
open IslandRestart IslandLadderLog StripClockCost StripSigned StripActive Clock24
open AdjacentSmall ChargeLanding

theorem advance {d e x i k : ℕ} (a : First d x i) (b : First e x k) (le : d≤e) :
    i+(e-d)≤k := by
  have ek := StripSigned.floor b
  let t := k-(e-d)
  have tk : t+(e-d)=k := by unfold t; omega
  have o := splitOdds x t (e-d)
  rw [tk] at o
  have hit : Hit d x t := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^(e-d))
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le le, ← pow_add, tk]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3)
      (show odds x t ≤ odds x k by omega))).trans b.1
  have it : i≤t := le_of_not_gt (fun g => a.2 t g hit)
  omega

variable {h d x i j : ℕ}

theorem exists_pair (l : 2^128≤h) (q : keep h x) (r : d∈Finset.Icc (h/16) (h/8)) :
    ∃ i j, First d x i ∧ First d (x+1) j := by
  have c := StripSpan.small l
  have p : 0<step h := by unfold step; positivity
  have m : d+7*step h≤h := by have := (Finset.mem_Icc.mp r).2; omega
  obtain ⟨i,_,u⟩ := IslandLadderPort.ceiling (x:=x) (fun e => q.1.2 (.inl e)) p m
  obtain ⟨j,_,v⟩ := IslandLadderPort.ceiling (x:=x+1) (fun e => q.1.2 (.inr e)) p m
  exact ⟨i,j,u,v⟩

theorem bounded (l : 2^128≤h) (q : keep h x) (r : d∈Finset.Icc (h/16) (h/8))
    (u : First d x i) (v : First d (x+1) j) : max i j ≤ h := by
  obtain ⟨a,b,f,g⟩ := exists_pair (d:=h/8) l q (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have m := (Finset.mem_Icc.mp r).2
  have ai := advance u f m
  have bj := advance v g m
  have s := earlier l (fun e => q.1.2 (.inl e)) f rfl
  have t := earlier l (fun e => q.1.2 (.inr e)) g rfl
  omega

theorem separated (l : 2^128≤h) (q : keep h x) (r : d∈Finset.Icc (h/16) (h/8))
    (u : First d x i) (v : First d (x+1) j)
    (z : ¬∃ t≤h, paidAt K 0 (8*d) t (x%2^t))
    (w : ¬∃ t≤h, paidAt K 1 (8*d) t (x%2^t)) :
    K (h/16) < max i j-min i j := by
  have m := bounded l q r u v
  have p : diff x := fun e => q.1.1.2.2 (e.mp q.1.1.2.1)
  have a : K i < gap x i := by
    by_contra! bad
    exact z ⟨i,by omega,AdjacentSmall.charge p bad,gate (by simpa using u)⟩
  have b : K j < gap x j := by
    by_contra! bad
    exact w ⟨j,by omega,AdjacentSmall.charge p bad,gate (by simpa using v)⟩
  have lo := (Finset.mem_Icc.mp r).1
  rcases le_total i j with s|s
  · have y := (StripLockGap.mono 5 1 (lo.trans (StripSigned.floor u))).trans_lt a
    have := StripLockGap.order u v s
    have e := splitOdds (x+1) i (j-i)
    rw [Nat.add_sub_of_le s] at e
    unfold K gap at *
    omega
  · have y := (StripLockGap.mono 5 1 (lo.trans (StripSigned.floor v))).trans_lt b
    have := StripLockGap.order v u s
    have e := splitOdds x j (i-j)
    rw [Nat.add_sub_of_le s] at e
    unfold K gap at *
    omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`DepthClocks.advance, #[`ChargeLanding.splitOdds]),
      (`DepthClocks.exists_pair, #[`IslandLadderPort.ceiling]),
      (`DepthClocks.bounded, #[`DepthClocks.advance, `StripSigned.earlier]),
      (`DepthClocks.separated, #[`DepthClocks.bounded, `StripLockGap.order, `StripActive.gate])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end DepthClocks
