"""Audit External targets after building External/verify.sh. Writes only to a temporary directory."""
from collections import Counter
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_goal_semantics import LEAN, ROOT, WORK

SCAN = r"""
import Lean
open Lean
def kind (g ty : Expr) : Bool :=
  ty.isConstOf `CollatzGoal.FinalBound || ty.isConstOf `DensityTargets.ZeroLower || g.eqv ty
partial def endpoint (g ty : Expr) : String :=
  if kind g ty then "s" else if ty.isAppOfArity `Iff 2 then
    if kind g ty.appArg! || kind g ty.appFn!.appArg! then "iff" else "-"
  else if ty.isForall then endpoint g ty.bindingBody!
  else "-"
def main (args : List String) : IO Unit := do
  let (t,_) ← readModuleData args[0]!
  let some c := t.constants.find? (·.name == `CollatzGoal.criterion) | throw (IO.userError "No goal")
  let g := c.type.appFn!.appArg!
  let mut count := 0
  for file in args.tail! do
    let (m,_) ← readModuleData file
    for ci in m.constants do
      count := count+1
      let n := ci.name.toString.toLower
      let e := endpoint g ci.type
      if n.endsWith "criterion" || n.endsWith "sufficient" || (ci.isTheorem && e != "-") then
        IO.println s!"{(System.FilePath.mk file).fileStem.get!} {ci.name} {ci.isTheorem} {ci.type.getForallBody.getAppFn.constName?.getD .anonymous} {e}"
  IO.eprintln s!"{count}"
"""
EDGE = r"""
import DensityFloor
import FloorClock
import FloorJoint
import FloorRefresh
import PooledSource
import JointCapacityGoal
import FloorBitsInt
import GridOdd
import FusePower
open Finset Filter Topology
open Q3ShellCount FloorClock
namespace SemanticTargets

-- M=4, D=3. At ordinary time 7, exactly 3 and 5 among 3, 5, 7 have hit 1.
#guard TriplePath.C^[7] 3 == 1
#guard TriplePath.C^[5] 5 == 1
#guard (List.range 8).all fun t => TriplePath.C^[t] 7 != 1

theorem short {h D : ℕ} (t : D < h) : misses h D = box h := by
  apply filter_true_of_mem
  intro b m e
  obtain ⟨i,q,v⟩ := mem_image.mp e
  have a := (FloorRefresh.speed b i).1
  rw [v,mul_one] at a
  have z := mem_range.mp q
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : i<h)).not_ge
    ((mem_Ico.mp m).1.trans a)

theorem size (h : ℕ) : (box h).card = 2^h := by
  simp [box, Nat.card_Ico, pow_succ', two_mul]

theorem shortFalse {d : ℕ → ℕ} (q : ∀ᶠ h in atTop, d h < h) :
    ¬ FloorClock.Test d := by
  obtain ⟨K,v⟩ := eventually_atTop.mp q
  intro a
  obtain ⟨h,l,t⟩ := a 1 K
  rw [one_mul, short (v h l), size] at t
  exact t.false

theorem deadlineFalse {d : ℕ → ℕ} (q : ∀ᶠ h in atTop, d h ≤ h) :
    ¬ FloorClock.Test d := by
  obtain ⟨K,v⟩ := eventually_atTop.mp q
  intro a
  obtain ⟨h,l,t⟩ := a 2 (K+1)
  have sub : (box h).erase (2^h) ⊆ misses h (d h) := by
    intro b mb
    obtain ⟨ne,m⟩ := mem_erase.mp mb
    apply mem_filter.mpr
    refine ⟨m,?_⟩
    intro e
    obtain ⟨i,r,w⟩ := mem_image.mp e
    have u := (FloorRefresh.speed b i).1
    rw [w,mul_one] at u
    exact ne (le_antisymm (u.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.le_of_lt_succ (mem_range.mp r)).trans (v h (by omega))))) (mem_Ico.mp m).1)
  have z := card_le_card sub
  have k := size h
  have m := Nat.lt_two_pow_self (n:=h)
  have e : 2^h ∈ box h := mem_Ico.mpr ⟨le_rfl, Nat.pow_lt_pow_right (by decide) (by omega)⟩
  rw [card_erase_of_mem e] at z
  omega

theorem empty (h : ℕ) (E : ℕ → Finset ℕ) (d : ℕ → ℕ) :
    ((FloorJoint.joint h ∅ E d).card : ℝ) / 2^h = 1 := by
  simp [FloorJoint.joint, size,div_self]

theorem rangeExists {l r c m : ℕ} (a : PortResidualCriterion.target c l r m) :
    l ≤ r := by
  by_contra! t
  unfold PortResidualCriterion.target at a
  simp [Nat.sub_eq_zero_of_le t] at a

theorem coeffZero (l : ℕ) : PortResidualCriterion.target 0 l l 0 := by
  simp [PortResidualCriterion.target, PortResidualCriterion.K]

theorem rows (n : ℕ) : (PooledSource.levels n).card = 22*n+1 := by
  rw [PooledSource.levels, Nat.card_Icc]
  omega

theorem bitEmpty (h : ℕ) : Ico (h/1) h = ∅ := by simp

theorem noSquare : ¬(∀ c L : ℕ, ∃ n>L,
  2*DensitySquare.D c * PortResidualRim.baseBill c (n*n) (2*(n*n)) ≤ n*3^(2*(n*n))) :=
  DensityFloor.square_obstruction

open GridAverage GridOdd GridVisit GridMoment

theorem timedBound (M J : ℕ) : (timed (2*M) J).card ≤ (2*M+1)/3 := by
  have a : (timed (2*M) J).card ≤ (Ico ((M+1)/3) M).card := by
    apply card_le_card_of_injOn (fun x => x/2)
    · intro x hx
      obtain ⟨m,t,o,_⟩ := mem_filter.mp hx
      have h := mem_range.mp m
      exact mem_Ico.mpr (by dsimp; omega)
    · intro x hx y hy e
      have h := (mem_filter.mp hx).2.2.1
      have i := (mem_filter.mp hy).2.2.1
      dsimp at e
      omega
  rw [Nat.card_Ico] at a
  omega

theorem denominator {M J D : ℕ} (a : 2 ≤ M) (p : 0 < D)
    (u : 2*M/D ≤ (timed (2*M) J).card) : 3 ≤ D := by
  have := u.trans (timedBound M J)
  by_contra! v
  interval_cases D <;> omega

theorem samplesBound (m J r N : ℕ) (p : checked m) :
    ∑ i ∈ range N, samples m J r N i ≤ N * W r := by
  calc
    _ ≤ ∑ _ ∈ range N, W r := by
      apply sum_le_sum
      intro i _
      have := GridVisit.cap p J r (N+i)
      unfold samples
      omega
    _ = _ := by simp

theorem needTwo {m J r N q : ℕ} (p : checked m) (l : 0<N)
    (u : 2*(N*W r) ≤ q * ∑ i ∈ range N, samples m J r N i) : 2 ≤ q := by
  have v := u.trans (Nat.mul_le_mul_left _ (samplesBound m J r N p))
  exact Nat.le_of_mul_le_mul_right v (by unfold W; positivity)

theorem parameters (B L : ℕ) : ∃ n k R : ℕ, L < k ∧ L ≤ R ∧ k*k+k ≤ n ∧
    n ≤ 2*(k*k) ∧ (B*B+50)*(R*R) ≤ 49*n := by
  let k := L+1+(B*B+50)*(L*L)
  have h : 1 ≤ k := by unfold k; omega
  have a : k ≤ k*k := by simpa using Nat.mul_le_mul_left k h
  refine ⟨2*(k*k),k,L,?_,le_rfl,by omega,le_rfl,?_⟩
  · unfold k; omega
  · have u : (B*B+50)*(L*L) ≤ k := by unfold k; omega
    omega

#print axioms timedBound
#print axioms denominator
#print axioms samplesBound
#print axioms needTwo
#print axioms parameters
#print axioms shortFalse
#print axioms deadlineFalse
#print axioms empty
#print axioms rangeExists
#print axioms coeffZero
#print axioms rows
#print axioms bitEmpty
#print axioms noSquare
end SemanticTargets
"""
AXIOMS = r"""
open Lean in
run_cmd do
  let e ← getEnv
  if e.contains `DensitySquare.sufficient then throwError "obsolete DensitySquare.sufficient"
  for n in #[@names@] do
    let some _ := e.find? n | throwError "missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "unexpected axioms {n} {axs}"
"""


def main():
    bridge = WORK / "bridge"
    paths = [bridge, WORK / "upstream/.lake/build/lib/lean", WORK / "local",
             *sorted(WORK.glob("deps/*/.lake/build/lib/lean"))]
    env = dict(os.environ, ELAN_TOOLCHAIN=(ROOT / "External/lean-toolchain").read_text().strip(),
               LEAN_PATH=os.pathsep.join(map(str, paths)))
    modules = sorted(bridge.glob("*.olean"))
    with TemporaryDirectory() as directory:
        scan = Path(directory) / "Scan.lean"
        scan.write_text(SCAN)
        lines = subprocess.check_output([LEAN, "--run", scan, bridge / "FinalGoal.olean", *modules],
                                        env=env, text=True, cwd=ROOT / "External")
    rows = sorted(s.split() for s in lines.splitlines())
    imports = "".join("import " + m + "\n" for m in sorted({r[0] for r in rows}))
    names = [r[1] for r in rows] + ["SemanticTargets." + line.split()[2]
                                    for line in EDGE.splitlines() if line.startswith("#print axioms ")]
    checks = AXIOMS.replace("@names@", ",".join(chr(96) + n for n in names))
    subprocess.run([LEAN, "-DwarningAsError=true", "--stdin"], input=imports + EDGE + checks,
                   check=True, text=True, env=env, cwd=ROOT / "External")
    for row in rows:
        print(*row)
    print(len(modules), "modules,", len(rows), "selected,", Counter(r[-1] for r in rows))


if __name__ == "__main__":
    main()

