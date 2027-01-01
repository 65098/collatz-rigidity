import Lake

open System Lake DSL

package «collatz-research» where version := v!"0.2.1"

lean_lib Snapshot where
  srcDir := "Snapshot"
  roots :=
  #[`AdjacentBand, `AdjacentCycle, `AdjacentIsland, `AdjacentLagBudget, `AdjacentLagExact, `AdjacentLagRoot,
    `AdjacentLagWindow, `AdjacentPacking, `AdjacentRectangle, `AdjacentSmall, `AfterGate, `AncestorPressure, `ArmCut,
    `ArmPort, `BandPair, `BasinDoor, `BasinPeak, `BasinRise, `BoundaryDescent, `BoundedBasin, `BranchFrame,
    `BranchScale, `CapMass, `CascadeMin, `CascadeShort, `ChainFirst, `ChainTrace, `ChargeLanding, `ChargeSeparation,
    `Clock24, `ClockCap, `ClockEscape, `ClockLift, `ClockSection, `CompetingBridge, `CorridorTest, `CoverBudget,
    `CrossScale, `CutCollision, `CutWitness, `CycleArms, `DeepFork, `DeepReturn, `DeepTriple, `DelayBarrier,
    `DelayChain, `DelaySchedule, `DistantPair, `DoorClock, `DoorWindow, `EdgeChains, `EffectiveClear, `EffectiveFamily,
    `EffectiveFee, `EffectivePair, `EffectiveScale, `EightArms, `EntropyCut, `EntryWindow, `ExitBarrier, `ExitDeadline,
    `ExitSieve, `ExitTransport, `ExplicitPorts, `FanActual, `FanCharges, `FanDeadline, `FastChain, `FirstClock,
    `FirstJoin, `FloorBand, `FloorLadder, `FloorRoot, `FloorTernary, `FloorUnion, `FloorVisits, `FoldShell,
    `ForkCollision, `ForkScreen, `ForwardFloors, `FreeFanCut, `FutureMinima, `FutureWeights, `GatePacking, `GateTest,
    `GuardEdgeTime, `GuardFront, `GuardGainTail, `GuardHalfCharge, `GuardImpostor, `GuardPair, `GuardPeakBand,
    `GuardPeakClock, `GuardPeakFamily, `GuardPeakLag, `GuardPeakOuter, `GuardPeakRows, `GuardRunBoundary, `GuardRunLoss,
    `GuardRunPack, `GuardRunWindow, `GuardSegment, `GuardSummit, `GuardSwitch, `GuardTreeTest, `GuardTwelve,
    `GuardTwoRuns, `GuardedCount, `GuardedWeight, `HeightGain, `HeightPool, `HoleThreshold, `HubVariance, `InverseExit,
    `InversePrefix, `IslandArms, `IslandCert, `IslandCopyBarrier, `IslandCopyCount, `IslandCount, `IslandEight,
    `IslandHeight, `IslandNine, `IslandRules, `IslandSlope, `IslandTenBase, `IslandTenCount, `IslandTenLift,
    `IslandTenRows, `JointClocks, `JointDelay, `JointEnergy, `JointEntry, `JointRetain, `JointReturn, `JointWindow,
    `JointWords, `LandingLift, `LandingMargins, `LandingSpread, `LandingTile, `LastOdd, `LateGap, `LateTrace,
    `LowTransfer, `MinCount, `MinLanding, `MinimumSpread, `MobileCount, `MobileFuture, `MobileGap, `MobileHybrid,
    `MobileLedger, `MobileLists, `MobileOctaves, `MobileSuffix, `MobileTail, `MovingCeiling, `MovingFrame, `MultiCover,
    `MutualFamily, `NegativeRoute, `NineDescent, `OddCharge, `OddInflow, `OptimalShell, `OrbitBirth, `OrbitCharge,
    `OrbitLeak, `OrbitMix, `OrbitPower, `OrbitPrefix, `OrbitProject, `OrbitTurn, `OrdinaryFirst, `OverlapShift,
    `PackingEnergy, `PairCycle, `PairDelay, `PairLaw, `PairTrace, `PeakMerge, `PeakRatio, `PeakWindow, `PhaseFork,
    `PhaseTransfer, `PooledCertificate, `PortControl, `PortCover, `PortCross, `PortGap, `PortMinimum, `PortPlateau,
    `PortSuffix, `PortTable, `PortalCount, `PortalMass, `PortalUnion, `PortalWeights, `PrimitiveAll, `PrimitivePeriodic,
    `PrimitiveRoots, `PrimitiveTail, `ProgressionCuts, `RatioMass, `RealWindow, `RecordBarrier, `RecordLists,
    `ResidualBudget, `ResidualTriple, `ResidueBranch, `ResidueBudget, `ReturnRise, `Rise265, `RiseClock, `RiseExact,
    `RiseFamilies, `RiseGain, `RiseLift, `RiseReturn, `RootCorridor, `RootLedger, `ScaleVariance, `SeedMass,
    `SharedFloors, `SharedGate, `SharedTrace, `SharedWindow, `SiblingFlow, `SiblingHub, `SideSplit, `SignEdges,
    `SignedBoundary, `SignedMass, `SingleShift, `SixReturn, `SlowCylinder, `SpineFan, `SpineLowMass, `SpineLowTail,
    `SpineLowWords, `SpineMass, `SpineMedian, `SpinePort, `SpineRecord, `SpineShift, `StableBasin, `StableEntry,
    `StableFamily, `StablePorts, `StrictFold, `Summit16, `Summit20, `SummitBudget, `SummitConflict, `SummitCore,
    `SummitCorrelation, `SummitDistinct, `SummitDoubleFail, `SummitDoubleLog, `SummitExactRate, `SummitFlex,
    `SummitFourSelect, `SummitGap, `SummitLift, `SummitMany, `SummitMargin, `SummitMultiplicity, `SummitOutlet,
    `SummitOutletUnique, `SummitPairTree, `SummitRate, `SummitResidue, `SummitRunCount, `SummitRuns, `SummitSeed,
    `SummitSharedWord, `SummitSix, `SummitSixDrop, `SummitSixLoss, `SummitSlice, `SummitSpeed, `SummitThreeMargin,
    `SummitTree, `SummitTriple, `TernaryBand, `TernaryEnergy, `TimelyJoint, `TripleAverage, `TripleCover, `TriplePath,
    `TriplePhase, `TripleRigidity, `TripleWitness, `TwinCapacity, `TwinMinimum, `TwinSaving, `TwoShifts, `WidePacking,
    `WindowCatch, `WordCover, `WordTriples]

@[default_target] lean_lib CollatzResearch where globs := #[`CollatzResearch, `Proofs.+]

-- The two papers share a checked, precompiled dependency tree. Serialize
-- the verification jobs so simultaneous targets cannot race during restore.
private def verifyPaper (dir : FilePath) (paper : String) : FetchM (Job Unit) :=
  Job.async do
    proc {
      cmd := "flock"
      args := #[".lake/paper-verification.lock", "bash", "verify_path.sh", paper]
      cwd := some dir
    }

target PaperI pkg : Unit := verifyPaper pkg.dir "PaperI"

target PaperII pkg : Unit := verifyPaper pkg.dir "PaperII"
