#!/usr/bin/env python3
"""Compile the depth and energy bridges and their local imports with Lean 4.30.0-rc2.

Run python3 local_build.py [output-directory] with lean on PATH.
Add the printed directory to LEAN_PATH for the integration build.
The local Lean 4.19 project is only read. No Lake or network access is needed.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

PROJECT = Path(__file__).resolve().parent.parent
ROOT = "Proofs.DepthBarrier"
VERSION = "4.30.0-rc2"
DEFAULT = PROJECT / ".lake" / "density" / "local"


def adapted(module, text):
    """Version-specific tactic adjustments confined to staged source copies."""
    if module == "Proofs.Competition":
        # Lean 4.30 simp changes d+p=0 to d=0 ∧ p=0 before h can fire.
        # Apply the original local inequality explicitly in excludeLast.
        old = "rw [f,empty] at eq\n      simpa [h] using eq"
        new = "rw [f,empty] at eq\n      simpa only [if_neg h, Nat.add_zero] using eq"
        if text.count(old) != 1:
            raise SystemExit("Recheck the Lean 4.30 adjustment in excludeLast")
        text = text.replace(old, new)
    return text


def source_path(module):
    path = Path(*module.split(".")).with_suffix(".lean")
    if module.startswith("Proofs."):
        return PROJECT / path
    return PROJECT / "Snapshot" / path


def build(output, reuse):
    output = output.resolve()
    if (output == PROJECT or PROJECT in output.parents) and not (PROJECT / ".lake") in output.parents:
        raise SystemExit("Use a separate output directory outside sources or under .lake.")
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(output))
    version = subprocess.check_output(["lean", "--version"], text=True, env=env).strip()
    if not re.search(r"version " + re.escape(VERSION) + r"[, )]", version):
        raise SystemExit(f"Expected Lean {VERSION}, got {version}")
    print(version, file=sys.stderr)
    built = {}

    def visit(module):
        if module == "Std":
            return version
        if module in built:
            return built[module]
        if not re.fullmatch(r"[A-Za-z0-9_.]+", module):
            raise SystemExit(f"Unexpected module name {module!r}")
        text = source_path(module).read_text(encoding="utf-8")
        imports = re.findall(r"^import[ \t]+(\S+)", text, re.M)
        parents = [visit(name) for name in imports]
        text = adapted(module, text)
        fingerprint = hashlib.sha256(
            "\n".join([version, module, *parents, text]).encode()
        ).hexdigest()
        src = Path(*module.split(".")).with_suffix(".lean")
        obj = src.with_suffix(".olean")
        stamp = output / src.with_suffix(".sha256")
        if (reuse and (output / obj).is_file() and stamp.is_file()
                and stamp.read_text().strip() == fingerprint):
            built[module] = fingerprint
            return fingerprint
        (output / src).parent.mkdir(parents=True, exist_ok=True)
        (output / src).write_text(text, encoding="utf-8")
        stamp.unlink(missing_ok=True)
        print(f"[{len(built)+1}] {module}", file=sys.stderr, flush=True)
        result = subprocess.run(
            ["lean", "-o", str(obj), str(src)], cwd=output, env=env,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        (output / src.with_suffix(".log")).write_text(result.stdout, encoding="utf-8")
        if result.returncode or re.search(r"sorryAx|declaration uses .sorry.", result.stdout):
            print(result.stdout, file=sys.stderr)
            raise SystemExit(f"Compilation or proof check failed for {module}")
        stamp.write_text(fingerprint + "\n")
        built[module] = fingerprint
        return fingerprint

    visit(ROOT)
    visit("Proofs.EnergyProgress")
    visit("Proofs.CentralSupport")
    visit("Proofs.ReachEnergy")
    visit("FloorTernary")
    visit("FloorRoot")
    visit("MobileLedger")
    visit("RootCorridor")
    visit("CorridorTest")
    visit("Proofs.ReverseTable")
    visit("Proofs.FiniteCorridor")
    visit("Proofs.PrimitiveSieve")
    visit("PrimitivePeriodic")
    visit("Proofs.PeriodicApprox")
    visit("Proofs.DyadicSampling")
    visit("ForwardFloors")
    visit("Proofs.SharedShell")
    visit("Proofs.DeadlineTrace")
    visit("Proofs.ScheduleShell")
    visit("Proofs.TimedSchedule")
    visit("Proofs.TimedPair")
    visit("Proofs.JointPair")
    visit("EffectiveScale")
    visit("EffectiveClear")
    visit("EffectiveFamily")
    visit("Proofs.ArmFamilies")
    visit("Proofs.StableSplit")
    visit("Proofs.StablePrefix")
    visit("Proofs.StablePort")
    visit("Proofs.HighPorts")
    visit("Proofs.TwinDeficit")
    visit("SideSplit")
    visit("GuardPair")
    visit("Proofs.HighBranch")
    visit("Proofs.AnyHigh")
    visit("Proofs.NonunitBasin")
    visit("GuardFront")
    visit("GuardSwitch")
    visit("Proofs.GuardTwo")
    visit("Proofs.GuardSparse")
    visit("Proofs.GuardTreeComplete")
    visit("FreeFanCut")
    visit("Proofs.FanOnset")
    visit("Proofs.GuardControl")
    visit("Proofs.FirstThreshold")
    visit("PortMinimum")
    visit("Proofs.UnitLift")
    visit("PortTable")
    visit("ExplicitPorts")
    visit("BranchFrame")
    visit("PortPlateau")
    visit("Proofs.LateBasin")
    visit("StableEntry")
    visit("Proofs.RectMass")
    visit("Proofs.PairPrune")
    visit("Proofs.JointMismatch")
    visit("CycleArms")
    visit("AdjacentCycle")
    visit("GatePacking")
    visit("SharedFloors")
    visit("Proofs.ScreenHorizon")
    visit("Proofs.FlowCover")
    visit("Proofs.TurnScale")
    visit("Proofs.TurnDyadic")
    visit("OrbitLeak")
    visit("InversePrefix")
    visit("GuardRunPack")
    visit("GuardRunLoss")
    visit("OrbitPrefix")
    visit("Proofs.IslandGap")
    visit("Proofs.IslandHeight")
    visit("IslandCount")
    visit("IslandArms")
    visit("IslandNine")
    visit("IslandEight")
    visit("IslandTenLift")
    visit("IslandTenBase")
    visit("IslandTenRows")
    visit("IslandTenCount")
    visit("IslandCopyBarrier")
    visit("IslandCopyCount")
    visit("Proofs.ClockSpread")
    visit("Proofs.GapsOften")
    visit("IslandHeight")
    visit("Proofs.EightResidue")
    visit("Proofs.IslandRoute")
    visit("SummitTree")
    visit("Proofs.OrbitCriterion")
    visit("OrbitPower")
    print(f"Built {len(built)} local modules.", file=sys.stderr)
    print(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", default=DEFAULT)
    parser.add_argument("--reuse", action="store_true", help="reuse unchanged local modules")
    args = parser.parse_args()
    build(args.output, args.reuse)
