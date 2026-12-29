import FuseCubic
namespace FuseSharp
open Finset Classical Clock24 CrossScale FuseCubic FuseCount FuseWarm
noncomputable section
variable {t x y H : ℕ}

theorem order (e : run x t = run y t) (u : y+2^t ≤ 3*x) : odds x t ≤ odds y t := by
  by_contra! a
  have l : 3^(odds y t+1) ≤ 3^odds x t := Nat.pow_le_pow_right (by decide) a
  have j : 3^odds x t*x ≤ 2^t*run x t := OddCharge.ordered x t
  rw [e] at j
  rw [pow_succ] at l
  linarith only [j,Nat.mul_le_mul_right x l,IslandPortRatioFutureDrop.affine y t,
    Nat.mul_le_mul_left (3^odds y t) u,show 0 < 3^odds y t by positivity]

theorem rigid (a : 2^t ≤ x) (e : run x t = run (x+1) t) : diff x t = 0 := by
  have p := Nat.two_pow_pos t
  have r := le_antisymm (order e (by omega)) (order e.symm (by omega))
  simp [diff,r]

theorem upper (L : ℝ) (p : 0 ≤ L) (a : 2^t ≤ x) :
    score L 0 t x ≤ L^3*fail t x (x+1) := by
  unfold fail
  split
  · rename_i e
    simp [score,rigid a e,potential]
  rw [mul_one]
  unfold score potential
  refine max_le (by positivity) ?_
  have d : 0 ≤ diff x t := abs_nonneg _
  norm_num
  by_cases v : diff x t ≤ L
  · linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg L),
      pow_nonneg d 3]
  have z := le_of_not_ge v
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p z 2) d,pow_nonneg p 3]

theorem sharp (p : 0 < H) (a : 2^(H*H) ≤ x) :
    2*(2:ℝ)^(H*H) ≤ 9*H*∑ i ∈ range (2^(H*H)), fail (H*H) (x+i) (x+i+1) := by
  have g := FuseCubic.lower (3*H) 0 (H*H-1) x
  rw [Nat.sub_add_cancel (by exact Nat.mul_pos p p),zero_add] at g
  have e : (H:ℝ)*H = ((H*H-1:ℕ):ℝ)+1 := by
    exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ H*H by exact Nat.mul_pos p p)).symm
  have v : 6*(H:ℝ)^2 ≤ potential (3*H) (H*H-1:ℕ) 1 := by
    apply le_trans _ (le_max_right ..)
    linarith only [e]
  have z := ((mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2:ℝ)^(H*H))).trans g).trans
    (sum_le_sum (fun i _ => upper (3*H) (by positivity) (a.trans (Nat.le_add_right x i))))
  rw [←mul_sum] at z
  apply le_of_mul_le_mul_left _ (show 0 < 3*(H:ℝ)^2 by positivity)
  linarith only [z]

def count (t x : ℕ) := ((range (2^t)).filter fun i => run (x+i) t ≠ run (x+i+1) t).card

theorem exactCount (t x : ℕ) : (count t x:ℝ) =
    ∑ i ∈ range (2^t), fail t (x+i) (x+i+1) := by
  unfold count fail
  rw [←mul_one (((range _).filter _).card:ℝ),←nsmul_eq_mul,←sum_const,sum_filter]
  simp

theorem both :
    ∃ K : ℝ, ∀ H x : ℕ, 0 < H → 2^(H*H) ≤ x →
      2*(2:ℝ)^(H*H) ≤ 9*H*(count (H*H) x:ℝ) ∧
      (H:ℝ)*count (H*H) x ≤ K*2^(H*H) := by
  obtain ⟨T,u⟩ := FuseTime.ready
  refine ⟨price T 0,?_⟩
  intro H x p a
  rw [exactCount]
  refine ⟨sharp p a,?_⟩
  have l := wide (h:=0) (c:=1) u p (le_refl 0) (by decide)
  simp only [clock,mul_zero,add_zero,Nat.cast_one] at l
  apply (mul_le_mul_of_nonneg_left (adjacent (H*H) x) (Nat.cast_nonneg H)).trans
  rw [mul_left_comm,mul_comm (price T 0)]
  exact mul_le_mul_of_nonneg_left l (by positivity)

def term (t : ℕ) : ℝ := (count t (2^t):ℝ)/2^t

/-- The raw same-clock envelope for label changes already diverges
    on square clocks, independently of any conjecture. -/
theorem diverge : ¬Summable term := by
  intro e
  have inj : Function.Injective (fun h : ℕ => h*h) := by
    intro i j l
    change i*i=j*j at l
    rcases lt_trichotomy i j with p|p|p
    · exact False.elim ((Nat.mul_self_lt_mul_self p).ne l)
    · exact p
    exact False.elim ((Nat.mul_self_lt_mul_self p).ne l.symm)
  have v := (e.comp_injective inj).mul_left 9
  apply Real.not_summable_one_div_natCast
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ v
  intro H
  change 1/(H:ℝ) ≤ 9*term (H*H)
  by_cases h : H=0
  · rw [h,Nat.cast_zero,div_zero];unfold term;positivity
  obtain ⟨_,f⟩ := both
  have d := (f H _ (Nat.pos_of_ne_zero h) le_rfl).1
  unfold term
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [d,show 0 < (2:ℝ)^(H*H) by positivity]
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`FuseDelay.cap, #[`FuseState.good,`padicValNat.pow_two_sub_one]),
    (`FuseDelay.factorial, #[]),
    (`FuseDelay.total, #[`FuseDelay.factorial,`padicValNat_factorial_le]),
    (`FuseDelay.upper, #[`FuseDelay.total]),
    (`FuseDelay.bend, #[]),
    (`FuseCharge.reduce, #[`FuseState.fall,`FuseDelay.bend,`FuseDelay.cap]),
    (`FuseCharge.floor, #[]),
    (`FuseCharge.start, #[`FuseRoot.evenZero,`FuseRoot.evenLo,`FuseRoot.up,`FuseRoot.flip,`FuseDelay.upper]),
    (`FuseCharge.step, #[`FuseCharge.reduce,`FuseCharge.start,`FuseDrift.outside]),
    (`FuseCharge.lower, #[]),
    (`FuseCharge.upper, #[`FuseDelay.upper,`FuseDrift.surcharge]),
    (`FuseTime.ready, #[`FuseMaximum.smallBox,`FuseLimit.limit]),
    (`FuseTime.bounds, #[]),
    (`FuseTime.recurrence, #[]),
    (`FuseTime.diff, #[`FuseTime.recurrence]),
    (`FuseTime.lower, #[]),
    (`FuseTime.drift, #[`FuseTime.diff,`FuseCharge.step]),
    (`FuseTime.stopped, #[`FuseTime.lower,`FuseTime.drift,`FuseTime.recurrence]),
    (`FuseTime.tail, #[`FuseTime.stopped,`FuseCharge.upper,`FuseLimit.decreasing]),
    (`FuseWarm.contract, #[`FuseRoot.error,`FuseRoot.evenLo,`FuseRoot.evenHi,`FuseRoot.up,`FuseRoot.flip,`FuseRoot.down]),
    (`FuseWarm.second, #[]),
    (`FuseWarm.smooth, #[`FuseWarm.second]),
    (`FuseWarm.warm, #[`FuseWarm.smooth,`FuseWarm.contract,`FuseTime.tail]),
    (`FuseWarm.wide, #[`FuseWarm.warm]),
    (`FuseShift.single, #[`FuseFamily.labels,`FuseUniform.finite,`FuseWarm.wide]),
    (`FuseShift.boundary, #[`FuseShift.single]),
    (`FuseShift.positive, #[]),
    (`FuseShift.uniform, #[`FuseShift.single]),
    (`FuseShift.exchange, #[]),
    (`FuseShift.average, #[`FuseShift.uniform,`FuseShift.exchange]),
    (`FuseLocal.tally, #[]),
    (`FuseLocal.point, #[]),
    (`FuseLocal.count, #[`FuseLocal.point]),
    (`FuseLocal.clockEq, #[]),
    (`FuseLocal.budget, #[`FuseShift.average,`FuseLocal.clockEq]),
    (`FuseLocal.upper, #[`FuseLocal.count,`FuseLocal.budget]),
    (`FuseBlocks.necessary, #[`BoundaryDensity.both,`FuseTime.ready,`FuseLocal.tally,`FuseLocal.upper]),
    (`FuseBlocks.inclusion, #[]),
    (`FuseBlocks.sufficient, #[`FuseBlocks.necessary,`FuseBlocks.inclusion]),
    (`FuseBlocks.valid, #[]),
    (`FuseBlocks.many, #[`FuseBlocks.necessary,`FuseBlocks.valid]),
    (`FuseSlice.costOne, #[]),
    (`FuseSlice.count, #[`FuseSlice.costOne,`FuseLocal.budget]),
    (`FuseSlice.line, #[`FuseSlice.count]),
    (`FuseSlice.room, #[]),
    (`FuseCover.upper, #[`FuseSlice.line,`FuseSlice.room,`FuseSieve.stabilize,`ResidueHarmonic.separated]),
    (`FusePower.available, #[]),
    (`FusePower.sufficient, #[`FuseCover.upper,`FuseTime.ready,`FuseSchedule.covers]),
    (`FusePower.necessity, #[`FusePower.sufficient,`FuseGoal.criterion]),
    (`FuseCubic.flat, #[]),
    (`FuseCubic.split, #[]),
    (`FuseCubic.pair, #[`FluxExcursion.branches,`FuseCubic.flat,`FuseCubic.split]),
    (`FuseCubic.advance, #[`FuseCubic.pair]),
    (`FuseCubic.lower, #[`FuseCubic.advance]),
    (`FuseSharp.order, #[`IslandPortRatioFutureDrop.affine,`OddCharge.ordered]),
    (`FuseSharp.rigid, #[`FuseSharp.order]),
    (`FuseSharp.upper, #[`FuseSharp.rigid]),
    (`FuseSharp.sharp, #[`FuseSharp.upper,`FuseCubic.lower]),
    (`FuseSharp.exactCount, #[]),
    (`FuseSharp.both, #[`FuseSharp.sharp,`FuseTime.ready,`FuseWarm.wide,`FuseCount.adjacent,`FuseSharp.exactCount]),
    (`FuseSharp.diverge, #[`FuseSharp.both,`Real.not_summable_one_div_natCast])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end FuseSharp
