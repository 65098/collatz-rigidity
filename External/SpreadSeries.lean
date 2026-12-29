import Proofs.ClockSpread
import GuardRunStack
namespace SpreadSeries
open ClockSpread GuardRunStack PrimitiveRoots

theorem pay (h : ℕ) (l : 128≤h) (N : ℕ) :
    (tally (Close (cut h)) N : ℝ)/2^h ≤ 2*(1/(h:ℝ)^2) := by
  have m : 7≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
  have u (n : ℕ) (e : 7≤n) : 4*(n+1)≤2^n := by
    induction n, e using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [Nat.pow_succ];omega
  have f := (u _ m).trans ((Nat.le_log2 (by omega : h≠0)).mp (Nat.le_refl _))
  have g : (h:ℝ)+1≤2^(h.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=h))
  have y : (h:ℝ)^2≤(2^(h.log2+1):ℝ)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have w : 0<h := by omega
  have c : (tally (Close (cut h)) N : ℝ)≤
      (((cut h:ℝ)+1)*((cut h:ℝ)+1)*2)*2^(cut h) := by
    exact_mod_cast ClockSpread.count (cut h) N
  have d : (cut h:ℝ)+1≤2^(h.log2+1) := by
    apply le_trans _ g
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le h _) 1
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((2^(h.log2+1):ℝ)*2^(h.log2+1)*2)*2^(cut h)*(2^(h.log2+1))^2 := by
      apply mul_le_mul (c.trans _) y (by positivity) (by positivity)
      gcongr
    _ = 2*(2:ℝ)^(cut h+4*(h.log2+1)) := by rw [pow_add (2:ℝ) (cut h),Nat.mul_comm 4,pow_mul];ring
    _ = _ := by rw [show cut h+4*(h.log2+1)=h by unfold cut;omega]

theorem finite (N : ℕ → ℕ) :
    Summable (fun h => (tally (Close (cut h)) (N h) : ℝ)/2^h) := by
  have a := (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left (2:ℝ)
  apply (summable_nat_add_iff 128).mp
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ ((summable_nat_add_iff 128).mpr a)
  exact fun i => pay (i+128) (by omega) _

def Far (h t : ℕ) := ¬Close (cut h) t ∧ ¬Close (cut h) (2*t) ∧ ¬Close (cut h) (2*t+1)

theorem pull (f : ℕ → ℕ) (inj : Function.Injective f) (small : ∀ t, f t ≤ 2*t+1) :
    Summable (rate (fun h t => Close (cut h) (f t))) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold rate; positivity) _
    (finite (fun h => 2*(2*2^h)))
  intro h
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [← Nat.one_mul (tally (Close (cut h)) _)]
  apply sumCover _ _ (fun y t => f t=y)
  · intro t l p
    exact ⟨f t,by have := small t; omega,p,rfl⟩
  intro y _ _
  apply FloorUnion.cover _ (fun _ t => f t=y)
  · exact fun _ _ p => ⟨0,by decide,p⟩
  exact fun _ _ _ _ _ _ u v => inj (u.trans v.symm)

private theorem discard (P Q : ℕ → ℕ → Prop) (d : ¬Summable (rate P)) (s : Summable (rate Q)) :
    ¬Summable (rate (fun h t => P h t ∧ ¬Q h t)) := by
  intro e
  apply d
  apply Summable.of_nonneg_of_le (fun h => by unfold rate; positivity) _ (s.add e)
  intro h
  unfold rate
  rw [← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (GuardRunPack.split _ _ _)

theorem single (P : ℕ → ℕ → Prop) (d : ¬Summable (rate P)) :
    ¬Summable (rate (fun h t => P h t ∧ ¬Close (cut h) t)) :=
  discard P (fun h => Close (cut h)) d (finite (fun h => 2*2^h))

theorem retain (P : ℕ → ℕ → Prop) (d : ¬Summable (rate P)) :
    ¬Summable (rate (fun h t => P h t ∧ Far h t)) := by
  have a := discard _ _ (single P d)
    (pull (fun t => 2*t) (by intro x y; dsimp only; omega) (fun t => Nat.le_succ _))
  have b := discard _ _ a
    (pull (fun t => 2*t+1) (by intro x y; dsimp only; omega) (fun t => le_rfl))
  simpa only [Far, and_assoc] using b

open Lean in
run_cmd do
  for (n,deps) in #[
      (`SpreadSeries.pay, #[`ClockSpread.count]),
      (`SpreadSeries.finite, #[`SpreadSeries.pay]),
      (`SpreadSeries.pull, #[`SpreadSeries.finite]),
      (`SpreadSeries.single, #[`SpreadSeries.finite, ``discard]),
      (`SpreadSeries.retain, #[`SpreadSeries.single, `SpreadSeries.pull, ``discard])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end SpreadSeries
