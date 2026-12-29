import StampCross
import StampLimit

namespace StampIntervals
open IslandPortRank IslandPortStamp

def Unique (k : ℕ) : Prop := ∀ y z u v r s,
  Stamp k y z u v → Stamp k y z r s → u = r ∧ v = s

theorem witness {k : ℕ} (w : 5 ≤ k) (p : ¬Unique k) :
    ∃ a b : ℤ, b ≠ 0 ∧ Change k a b := by
  unfold Unique at p
  push Not at p
  obtain ⟨y,z,u,v,r,s,l,m,q⟩ := p
  have c : Change k (r-u) (s-v) :=
    ⟨y,z,u,v,l,by rw [show u+(r-u)=r by omega,show v+(s-v)=s by omega]; exact m⟩
  refine ⟨_,_,?_,c⟩
  intro e
  have t := (bound c).2
  rw [e,Int.cast_zero,zero_mul,add_zero] at t
  have d := StampExact.vertical (by omega : 3 ≤ k) t
  exact q (by omega) (by omega)

/-- A run of overlapping windows cannot all admit distinct stamps for one pair. -/
theorem intervals (H : ℕ) :
    ∃ N ≥ H, ∀ k : ℕ, N ≤ k → k ≤ N + N/2 → Unique k := by
  by_contra! p
  have f (i : ℕ) : ∃ k : ℕ, H+5+i ≤ k ∧ k ≤ H+5+i+(H+5+i)/2 ∧
      ∃ a b : ℤ, b ≠ 0 ∧ Change k a b := by
    obtain ⟨k,l,u,t⟩ := p (H+5+i) (by omega)
    exact ⟨k,l,u,witness (by omega) t⟩
  choose k l u v using f
  choose a b nz ch using v
  have adj (i : ℕ) : a i*b (i+1) = a (i+1)*b i := by
    have := l i
    have := u i
    have := l (i+1)
    have := u (i+1)
    rcases le_total (k i) (k (i+1)) with e|e
    · exact StampCross.rank (by omega) e (by omega) (ch i) (ch (i+1))
    exact (StampCross.rank (by omega) e (by omega) (ch (i+1)) (ch i)).symm
  have fixed (i : ℕ) : a 0*b i = a i*b 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      apply mul_right_cancel₀ (nz i)
      linear_combination b (i+1) * ih + b 0 * adj i
  obtain ⟨K,g⟩ := StampLimit.escape (a 0) (b 0) (nz 0)
  exact g (k K) (by have := l K; omega) _ _ (nz K) (ch K) (fixed K)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`StampIntervals.witness, #[`IslandPortRank.bound, `StampExact.vertical]),
      (`StampIntervals.intervals, #[`StampIntervals.witness, `StampCross.rank, `StampLimit.escape])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end StampIntervals
