import PhaseMatching

namespace PhaseDistance
open IslandPortPhase IslandLadderLog StripTiles

private theorem lineBound {h y z : ℕ} {u v : ℤ} (l : 2^128≤h)
    (e : Exact h (h/2) y z u v) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 2 ∧ Real.log r = u*Real.log 2 + v*Real.log 3 ∧
      |(z:ℝ) - r*y| ≤ 6*step h+2 := by
  obtain ⟨x,i,j,_,_,_,_,a,b,rfl,rfl⟩ := e
  have w := (StripSpan.half l).1
  have bound := w.2.1
  have pos : 0 < step h := by unfold step; omega
  have f := IslandPortPhase.fit (by omega) pos w.1.2 a b
  refine ⟨_,?_,?_,IslandPortStamp.logged _ _ _ _,f⟩
  · unfold factor scale
    positivity
  · have m := size a.2.2.1
    have n := size b.2.2.1
    simp only [Nat.add_zero] at m
    unfold factor
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem close {h D : ℕ} {S : Finset (ℕ × ℕ)} (l : 2^128≤h)
    (a : PhaseMatching.Single h S) {p q : ℕ × ℕ} (x : p∈S) (y : q∈S)
    (d : p.1<q.1+D) : p.2 < q.2+2*D+12*step h+4 := by
  obtain ⟨u,v,t⟩ := a.2
  obtain ⟨r,rp,rb,re,rx⟩ := lineBound l (t p x)
  obtain ⟨s,sp,_,se,sy⟩ := lineBound l (t q y)
  have eq : r=s := Real.log_injOn_pos rp sp (re.trans se.symm)
  subst s
  have g := mul_lt_mul_of_pos_left (show (p.1:ℝ)<q.1+D by exact_mod_cast d) rp
  have k := mul_le_mul_of_nonneg_right rb (Nat.cast_nonneg D)
  have z : (p.2:ℝ) < q.2+2*D+12*step h+4 := by
    linarith only [g,k,(abs_le.mp rx).2,(abs_le.mp sy).1]
  exact_mod_cast z

open Lean in
run_cmd do
  for (n,deps) in #[
      (``lineBound, #[`IslandPortPhase.fit, `IslandPortStamp.logged, `StripSpan.half]),
      (`PhaseDistance.close, #[`PhaseMatching.Single, ``lineBound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end PhaseDistance
