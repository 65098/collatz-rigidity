import GuardDualFuture

namespace ForestLateStrip
open GuardDualTable GuardDualFuture ForestGateFamily Classical Finset CrossScale Clock24
open FloorVisits IslandPortGateDest

variable {n : ℕ}
theorem cover {K T R : ℕ} (k : 1≤K) (p : 2^height n≤K*R) {F : Data n} (g : Ok F)
    {j l : Fin (n+1)} (e : Near K T (F.z j) (F.v l)) :
    ∃ a∈list T, ∃ b∈list T, 0<b ∧ a≤8*b ∧ b≤8*a ∧
      a*F.z j≤b*F.v l+24*b*R ∧ b*F.v l≤a*F.z j+24*b*R := by
  obtain ⟨t,f,u,c,h,v,q,r⟩ := e
  obtain ⟨y,m,z,_⟩ := g.2 j
  obtain ⟨y',m',_,w,_⟩ := g.2 l
  have high {x a i : ℕ} (d : Fin (n+1)) (s : X F d≤x) (b : Landing (2^height n) x a i) :
      2^height n < 2*a := by
    obtain ⟨o,s0,_⟩ := g.2 d
    have low := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp s0).1)).2.1
    apply highSide b
    by_contra! l0
    have d0 := b.1.trans_le b.2.1
    rw [Nat.eq_zero_of_le_zero l0,run] at d0
    exact (Nat.pow_lt_pow_right (by decide : 1<2)
      (show height n<F.h d by have := o.1; unfold height; omega)).not_ge (low.trans (s.trans d0))
  have a0 := ratio k v q
  have b0 := ratio k h r
  obtain ⟨i,x1,x2⟩ := strip k p (high j le_rfl z) w.2.1 a0 b0
  have i' := (strip k p (high l (Nat.le_succ _) w) z.2.1 b0 a0).1
  have L {x i t : ℕ} (a : i≤T) (b : t≤T) : A (odds x i) t∈list T :=
    mem_image.mpr ⟨(_,t),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((ForestGateFiber.oddCount x _).trans a)),mem_range.mpr (Nat.lt_succ_of_le b)⟩,rfl⟩
  exact ⟨_,L f c,_,L c f,by unfold A;positivity,i,i',x1,x2⟩

open Lean in
run_cmd do
  let n := `ForestLateStrip.cover
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardDualFuture.strip, `GuardDualFuture.ratio, `IslandPortGateDest.highSide] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestLateStrip
