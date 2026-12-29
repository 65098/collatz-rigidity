"""Run after building the external bridge. No project sources or artifacts are written."""
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
WORK = (ROOT / "External" / (os.environ.get("DENSITY_WORK") or "../.lake/density")).resolve()
LEAN = str(Path(os.environ["DENSITY_LEAN_BIN"]).resolve() / "lean") if os.getenv("DENSITY_LEAN_BIN") else "lean"

CHECK = r"""
import DensityTargets
import DensityFloor
import ScaleBad
import EventualLateLaw
import GuardMeterRoots

namespace GoalRegression
open Finset Filter Topology CollatzResearch
open scoped Classical

def ordinary (x : ℕ) := if x%2 = 0 then x/2 else 3*x+1
def reaches (x : ℕ) := ∃ t : ℕ, ordinary^[t] x = 1
def conjecture := ∀ x : ℕ, 0 < x → reaches x

theorem clock (x t : ℕ) : ordinary^[t] x = TriplePath.orbit x t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, TriplePath.orbit]
    exact ih _

theorem valid (x : ℕ) : reaches x ↔ GateTest.Converges x := by
  rw [← ordinary_iff_shortcut]
  simp only [reaches, TriplePath.hits, clock]

theorem goals : conjecture ↔ ∀ x, 0 < x → GateTest.Converges x :=
  forall_congr' fun x => imp_congr_right fun _ => valid x

theorem zero : ¬reaches 0 := by
  rintro ⟨t,h⟩
  have eq : ordinary^[t] 0 = 0 := Function.iterate_fixed (show ordinary 0 = 0 by rfl) t
  omega

noncomputable def failures (N : ℕ) := ((Ico 1 N).filter fun x => ¬ reaches x).card

theorem prefixCard (N : ℕ) : badPrefix N = failures N := by
  apply Nat.cast_injective (R := ℝ)
  rw [← NetBad.count, NetCount.num, failures]
  have e : (range N).filter NetBad.E = (Ico 1 N).filter (fun x => ¬ reaches x) := by
    ext x
    simp only [mem_filter, mem_range, mem_Ico, NetBad.E, valid, Nat.one_le_iff_ne_zero,
      Nat.pos_iff_ne_zero]
    tauto
  rw [e]

theorem lower : conjecture ↔ ∀ C L : ℕ, ∃ N > L, C * failures N < N := by
  rw [goals, ← DensityTargets.criterion]
  simp only [DensityTargets.ZeroLower, prefixCard]

theorem rate : Tendsto (fun N => (failures N : ℝ) / N) atTop (𝓝 ScaleBad.density) := by
  simpa only [prefixCard] using ScaleBad.exactRate

theorem density : conjecture ↔ ScaleBad.density ≤ 0 :=
  goals.trans ScaleBad.criterion.symm

def shortcut (x : ℕ) := if x%2 = 0 then x/2 else (3*x+1)/2

theorem step (x t : ℕ) : CrossScale.run x t = shortcut^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [CrossScale.run, ih, Function.iterate_succ_apply']
    rfl

theorem parity (x n : ℕ) :
    Clock24.odds x n = ∑ i ∈ range n, (shortcut^[i] x)%2 := by
  induction n with
  | zero => simp [Clock24.odds]
  | succ n ih => rw [Clock24.odds, ih, step, sum_range_succ]

def window (T L x : ℕ) := ∀ t, T ≤ t → t ≤ T+L →
  shortcut^[t] x ≤ 2 ∧
    37*t+20 ≤ 8*(∑ i ∈ range (9*t), (shortcut^[i] (shortcut^[t] (x+1)))%2)

theorem strip (T L x : ℕ) : GuardArmStrip.Strip T L x ↔ window T L x := by
  simp only [GuardArmStrip.Strip, GuardArmLayers.Test, parity, step, window]
  constructor
  · intro a t p q
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
    exact a ⟨j,by omega⟩
  · intro a j
    exact a (T+j.val) (by omega) (by omega)

noncomputable def mass (T L : ℕ) := ∑ h ∈ range (T+2),
  (((Ico (2^h) (2^(h+1))).filter (window T L)).card : ℝ) / 2^h

theorem meter (C T L : ℕ) : GuardArmMeter.pass C T L = true ↔ mass T L ≤ C := by
  rw [GuardArmMeter.passEq, GuardArmStrip.total, GuardArmStrip.mass, mass]
  apply iff_of_eq
  apply congrArg (fun r : ℝ => r ≤ C)
  apply sum_congr rfl
  intro h _
  rw [GuardMeterRoots.tallyEq]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / 2^h)
  ext x
  simp only [mem_filter, mem_range, mem_Ico, pow_succ', strip]
  tauto

theorem finalBound : conjecture ↔ ∃ C : ℕ, ∀ H : ℕ, ∃ T ≥ H, ∃ L, mass T L ≤ C := by
  rw [goals, CollatzGoal.criterion]
  simp only [CollatzGoal.FinalBound, meter]

theorem late (t : ℕ → ℕ) (v : ∀ h, 5*(h+1) ≤ t h) :
    conjecture ↔ Tendsto (fun h : ℕ =>
      (((Ico (2^h) (2^(h+1))).filter fun x : ℕ =>
        ∀ i ≤ h, 2 ≤ shortcut^[t h + i] x).card : ℝ) / 2^h) atTop (𝓝 0) := by
  rw [goals, ← EventualLateLaw.finiteCriterion v]
  unfold EventualLateLaw.finiteRate FloorLaw.freq Q3ShellCount.box
  simp only [step]

-- Guard against reintroducing the impossible shared ceiling.
def oldSquare : Prop := ∀ c L : ℕ, ∃ n > L,
  2 * DensitySquare.D c * PortResidualRim.baseBill c (n*n) (2*(n*n)) ≤ n*3^(2*(n*n))

theorem retired : ¬oldSquare :=
  DensityFloor.square_obstruction

open Lean in
run_cmd do
  for n in #[`GoalRegression.retired, `GoalRegression.zero, `GoalRegression.lower, `GoalRegression.rate,
      `GoalRegression.density, `GoalRegression.finalBound, `GoalRegression.late] do
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    logInfo m!"Checked {n} {axs}"

#guard ordinary^[7] 3 == 1
#guard CrossScale.run 3 5 == 1
#guard GuardArmMeter.pass 0 0 0
"""


def iterate(x, n):
    odd = 0
    for _ in range(n):
        odd += x % 2
        x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
    return x, odd


def test(t, x):
    left, _ = iterate(x, t)
    right, _ = iterate(x + 1, t)
    _, odd = iterate(right, 9 * t)
    return left <= 2 and 8 * odd >= 37 * t + 20


def main():
    paths = [WORK / "bridge", WORK / "upstream/.lake/build/lib/lean", WORK / "local",
             *sorted(WORK.glob("deps/*/.lake/build/lib/lean"))]
    checks = [CHECK]
    for start, length in [(6, 0), (7, 0), (7, 1)]:
        hits = [x for x in range(1, 2 ** (start + 2))
                if all(test(t, x) for t in range(start, start + length + 1))]
        value = sum(2 ** (start + 2 - x.bit_length()) for x in hits)
        checks.append(f"#guard GuardArmMeter.meter {start} {length} {start + 2} == {value}")
        print(f"T={start} L={length} hits={hits} scaled={value}", flush=True)
    checks.append("end GoalRegression")
    env = dict(os.environ, ELAN_TOOLCHAIN=(ROOT / "External/lean-toolchain").read_text().strip(), LEAN_PATH=os.pathsep.join(map(str, paths)))
    result = subprocess.run([LEAN, "-DwarningAsError=true", "--stdin"], cwd=ROOT / "External",
                            env=env, input="\n".join(checks) + "\n", text=True)
    raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
