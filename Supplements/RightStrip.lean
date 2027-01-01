import StripRoot
import FuseSharp
namespace RightStrip
open GuardArmStrip ExitRecord PrimitiveRoots OddCharge WordCover Classical StripRoot
noncomputable section

def frac (k : ℕ) := (tally (SummitResidue.Bad k) (2^k) : ℝ) / 2^k

theorem sharp (T L h k : ℕ) (p : k+1≤h) : row T L h ≤ frac k := by
  let P := fun x => SummitResidue.Bad k (x%2^k)
  let Q := fun x => 2^h≤x ∧ Strip T L x
  let N := 2^h
  let M := 2^(h-k)
  have rep : tally P N = M*tally (SummitResidue.Bad k) (2^k) := by
    have d : N=M*2^k := by unfold N M; rw [←pow_add,Nat.sub_add_cancel (by omega)]
    change tally _ _ = _
    rw [d]
    exact AdjacentSmall.repeatCount _ _ (Nat.two_pow_pos _) _
  have rep2 : tally P (2*N) = 2*tally P N := by
    have d : 2*N=(2*M)*2^k := by
      unfold N M; rw [mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
    rw [rep,d,←mul_assoc]
    exact AdjacentSmall.repeatCount _ _ (Nat.two_pow_pos _) _
  have e (n : ℕ) : tally P N+tally Q n ≤ tally P (max N n) := by
    induction n with
    | zero => simp [tally,bill]
    | succ n ih =>
      by_cases w : N≤n
      · rw [max_eq_right (by omega : N≤n+1)]
        rw [max_eq_right w] at ih
        unfold tally at *
        rw [bill, bill.eq_2 _ n, ←add_assoc]
        apply Nat.add_le_add ih
        by_cases g : Q n
        · have a : P n := lateActive (by decide : 1≤1)
            (le_trans (Nat.pow_le_pow_right (by decide : 0<2) p) g.1) (Or.inr ⟨T,L,g.2⟩)
          simp [bit,g,a]
        · simp [bit,g]
      · rw [max_eq_left (by omega : n+1≤N)]
        rw [max_eq_left (by omega : n≤N)] at ih
        have z : ¬Q n := fun v => w v.1
        unfold tally at *
        rw [bill.eq_2 _ n]
        simpa [bit,z] using ih
  have v := e (2*N)
  rw [max_eq_right (by omega : N≤2*N),rep2] at v
  have a : tally Q (2*N) ≤ M*tally (SummitResidue.Bad k) (2^k) := by rw [←rep];omega
  unfold row frac
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr a) (by positivity))
  unfold M
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,←pow_add,Nat.sub_add_cancel (by omega),mul_comm]

open Finset Clock24 CrossScale SummitResidue

theorem realBad {t i : ℕ} (p : i<2^t) :
    run (2^t+i) t ≠ run (2^t+i+1) t ↔ Bad t i := by
  have m : (2^t+i)%2^t=i := by rw [Nat.add_comm, Nat.add_mod_right,Nat.mod_eq_of_lt p]
  constructor
  · intro h
    simpa only [m] using project h
  · intro h e
    have o : odds (2^t+i) t = odds (2^t+i+1) t := by
      have f := FuseSharp.rigid (x:=2^t+i) (t:=t) (by omega) e
      rw [FuseCubic.diff,abs_eq_zero,sub_eq_zero] at f
      exact_mod_cast f
    exact (AdjacentLagExact.balancedMod _ _).mp ⟨e,o⟩ (by rwa [m])

theorem term (t : ℕ) : frac t = FuseSharp.term t := by
  have e (n : ℕ) : tally (Bad t) n = ((range n).filter (Bad t)).card := by
    induction n with
    | zero => simp [tally,bill]
    | succ n ih =>
      unfold tally at *
      rw [bill,ih,range_add_one,filter_insert]
      by_cases b : Bad t n <;> simp [b,bit]
  unfold frac FuseSharp.term FuseSharp.count
  rw [e,filter_congr (s:=range (2^t)) (p:=fun i => run (2^t+i) t ≠ run (2^t+i+1) t)
    (q:=Bad t) (fun i h => realBad (mem_range.mp h))]

theorem obstruction : ¬Summable frac := by
  rw [show frac = FuseSharp.term from funext term]
  exact FuseSharp.diverge
#print axioms sharp
#print axioms realBad
#print axioms term
#print axioms obstruction
end
end RightStrip
