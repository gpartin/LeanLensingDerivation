/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/

import Mathlib.Util.AssertNoSorry
import LightDeflection

open Lean Meta Elab Command

private meta def allowedFoundationAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

run_cmd do
  let expected : List String := ["LightDeflection", "LightDeflection.Bounds", "LightDeflection.Bundle", "LightDeflection.Controls", "LightDeflection.Flux", "LightDeflection.Optics", "LightDeflection.Phase", "LightDeflection.Point", "LightDeflection.Response",
    "LightDeflection.Inner",
    "LightDeflection.SlowPhase",
    "LightDeflection.Entry",
    "LightDeflection.Passage",
    "LightDeflection.Boundary",
    "LightDeflection.Readout",
    "LightDeflection.Split",
    "LightDeflection.Lens",
    "LightDeflection.Pulse",
    "LightDeflection.Detection",
    "LightDeflection.Lensing",
    "LightDeflection.Native",
    "LightDeflection.Crossing",
    "LightDeflection.Edge",
    "LightDeflection.Beam",
    "LightDeflection.Front",
    "LightDeflection.Hits",
    "LightDeflection.Weights",
    "LightDeflection.Projection",
    "LightDeflection.ResponseEdge",
    "LightDeflection.Packet",
    "LightDeflection.Tip",
    "LightDeflection.Work",
    "LightDeflection.Current",
    "LightDeflection.Meter",
    "LightDeflection.TipMeter",
    "LightDeflection.Mirror",
    "LightDeflection.Aperture",
    "LightDeflection.Variation",
    "LightDeflection.Gate",
    "LightDeflection.Complete",
    "LightDeflection.Inference",
    "LightDeflection.Calibration",
    "LightDeflection.Surface",
    "LightDeflection.GreenOrder",
    "LightDeflection.Routes",
    "LightDeflection.Coherence",
    "LightDeflection.WorkOrder",
    "LightDeflection.LinkAlgebra",
    "LightDeflection.Head",
    "LightDeflection.Fan",
    "LightDeflection.Screen",
    "LightDeflection.Six",
    "LightDeflection.Plane",
    "LightDeflection.Turn",
    "LightDeflection.Downstream",
    "LightDeflection.Margin",
    "LightDeflection.Carry",
    "LightDeflection.Echo",
    "LightDeflection.Orientation",
    "LightDeflection.Flow",
    "LightDeflection.FieldBound",
    "LightDeflection.TwoPlanes",
    "LightDeflection.Pass",
    "LightDeflection.Certificate",
    "LightDeflection.Matched",
    "LightDeflection.Survival",
    "LightDeflection.StraightPartner",
    "LightDeflection.Moment",
    "LightDeflection.Stored",
    "LightDeflection.Polar",
    "LightDeflection.Entire",
    "LightDeflection.Transient",
    "LightDeflection.Clearance",
    "LightDeflection.TwoRelease",
    "LightDeflection.Changing",
    "LightDeflection.Departure",
    "LightDeflection.ExitBalance",
    "LightDeflection.Delayed",
    "LightDeflection.FirstChange",
    "LightDeflection.PairedChanges",
    "LightDeflection.PumpMirror",
    "LightDeflection.ReturnOrbit",
    "LightDeflection.ReturnSum",
    "LightDeflection.NoLimit",
    "LightDeflection.Fading",
    "LightDeflection.PairLimit",
    "LightDeflection.Accumulation",
    "LightDeflection.LoadCancellation",
    "LightDeflection.Reduced",
    "LightDeflection.AllSites",
    "LightDeflection.InteractionBound",
    "LightDeflection.WorkDifference",
    "LightDeflection.NetBound",
    "LightDeflection.Quadratic",
    "LightDeflection.PacketBound",
    "LightDeflection.WeakBound",
    "LightDeflection.LimitBound",
    "LightDeflection.CrossCost",
    "LightDeflection.CrossSum",
    "LightDeflection.Optimize",
    "LightDeflection.AllTimes",
    "LightDeflection.ReversalFloor",
    "LightDeflection.Sustained",
    "LightDeflection.WeakPassage",
    "LightDeflection.OpticalBound",
    "LightDeflection.Switching",
    "LightDeflection.NativeFalloff",
    "LightDeflection.FullCoefficient",
    "LightDeflection.InteractionFloor",
    "LightDeflection.Flight",
    "LightDeflection.FlightBalance",
    "LightDeflection.FlightCenter",
    "LightDeflection.FlightCone",
    "LightDeflection.FlightAngle",
    "LightDeflection.FlightScale",
    "LightDeflection.FlightReturn",
    "LightDeflection.FirstPlane",
    "LightDeflection.SignedFront",
    "LightDeflection.ClockSigns",
    "LightDeflection.FrontSigns",
    "LightDeflection.BrightPlane",
    "LightDeflection.TransferChain",
    "LightDeflection.LayerGrowth",
    "LightDeflection.CoefficientLaw",
    "LightDeflection.ForwardLimit",
    "LightDeflection.ParityTail",
    "LightDeflection.OutwardRate",
    "LightDeflection.MirrorOnset",
    "LightDeflection.KickMemory",
    "LightDeflection.MirrorKicks",
    "LightDeflection.ScreenThreshold",
    "LightDeflection.MirrorChecks",
    "LightDeflection.PairLedger",
    "LightDeflection.LinkShares",
    "LightDeflection.EntryShares",
    "LightDeflection.LinkRecord",
    "LightDeflection.LinkBarrier",
    "LightDeflection.ThirdDrive",
    "LightDeflection.ReceiverPower",
    "LightDeflection.BridgeExchange",
    "LightDeflection.ThirdBridge",
    "LightDeflection.DriveHistory",
    "LightDeflection.ThirdTest",
    "LightDeflection.DirectLimit",
    "LightDeflection.DrivePassage",
    "LightDeflection.SiteForces",
    "LightDeflection.ScreenForm",
    "LightDeflection.MirrorNorm",
    "LightDeflection.CollectiveBound",
    "LightDeflection.ForceSlope",
    "LightDeflection.NativeCap",
    "LightDeflection.CollectivePassage",
    "LightDeflection.PulseBudget",
    "LightDeflection.CollectiveTail",
    "LightDeflection.PulsePower",
    "LightDeflection.SignedResponse",
    "LightDeflection.SignedTail",
    "LightDeflection.RowFloor",
    "LightDeflection.OutwardBlock",
    "LightDeflection.CutoffCrossing",
    "LightDeflection.ReserveFailure",
    "LightDeflection.RightStream",
    "LightDeflection.ForwardAperture",
    "LightDeflection.FiniteHeading",
    "LightDeflection.RightCompletion",
    "LightDeflection.ForwardPassage",
    "LightDeflection.ApertureMargin",
    "LightDeflection.ApertureTail",
    "LightDeflection.SignedPassage",
    "LightDeflection.PassageBlock",
    "LightDeflection.CarrierEnergy",
    "LightDeflection.CarrierPass",
    "LightDeflection.CarrierEscape",
    "LightDeflection.CarrierHeading",
    "LightDeflection.OccupiedPhases",
    "LightDeflection.OccupiedCount",
    "LightDeflection.OccupiedLaunch",
    "LightDeflection.ModalDrive",
    "LightDeflection.LaunchScores",
    "LightDeflection.ModalFlux",
    "LightDeflection.PairTransport",
    "LightDeflection.PairDirection",
    "LightDeflection.PairWindow",
    "LightDeflection.PairForce",
    "LightDeflection.PairPassage",
    "LightDeflection.PairScope",
    "LightDeflection.BeamImpulse",
    "LightDeflection.ForceReversal",
    "LightDeflection.ForceCurrent",
    "LightDeflection.ForcePlane",
    "LightDeflection.ImpulsePassage",
    "LightDeflection.ImpulseBudget",
    "LightDeflection.ImpulseSign",
    "LightDeflection.LinkSquares",
    "LightDeflection.DetectorBand",
    "LightDeflection.BandWindow",
    "LightDeflection.BandRelease",
    "LightDeflection.BandSign",
    "LightDeflection.SlabSteering",
    "LightDeflection.TransportSplit",
    "LightDeflection.SliceCancellation",
    "LightDeflection.SidewaysPair",
    "LightDeflection.SpringBoundary",
    "LightDeflection.LateralDrive",
    "LightDeflection.SignedRemainder",
    "LightDeflection.ReleaseRate",
    "LightDeflection.SignedDrive",
    "LightDeflection.DriveRemainder",
    "LightDeflection.GlobalImpulse",
    "LightDeflection.GlobalCurrent",
    "LightDeflection.GlobalLaunch",
    "LightDeflection.GlobalMoment",
    "LightDeflection.GlobalForward",
    "LightDeflection.OutgoingMoment",
    "LightDeflection.OutgoingControl",
    "LightDeflection.GlobalBearing",
    "LightDeflection.EscapeCone",
    "LightDeflection.MovingBearing",
    "LightDeflection.EscapeSign",
    "LightDeflection.ForwardVisibility",
    "LightDeflection.GlobalDecision",
    "LightDeflection.SourceSlope",
    "LightDeflection.RaySupport",
    "LightDeflection.TwoHop",
    "LightDeflection.PathDifferential",
    "LightDeflection.PathOrder",
    "LightDeflection.ShellRead",
    "LightDeflection.ShellSlope",
    "LightDeflection.FrontExclusion",
    "LightDeflection.TrailingBulk",
    "LightDeflection.CombinedSlope",
    "LightDeflection.NativeOnset",
    "LightDeflection.ForceTangent",
    "LightDeflection.WeakResponse",
    "LightDeflection.GateStorage",
    "LightDeflection.CrestStorage",
    "LightDeflection.TrailingMass",
    "LightDeflection.OwnDirection",
    "LightDeflection.ParityEnergy",
    "LightDeflection.TailForces",
    "LightDeflection.TailWings",
    "LightDeflection.ForceWindow",
    "LightDeflection.LateResponse",
    "LightDeflection.TailPersistence"]
  let env ← getEnv
  for m in expected do
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "missing module {m}"
  for h : moduleIdx in *...env.header.moduleNames.size do
    let moduleName := env.header.moduleNames[moduleIdx]
    if expected.contains moduleName.toString then
      logInfo m!"LightDeflection_AUDITED_MODULE {moduleName}"
      let moduleData := env.header.moduleData[moduleIdx]!
      for h : declarationIdx in *...moduleData.constNames.size do
        let name := moduleData.constNames[declarationIdx]
        let some _info := env.find? name |
          throwError "production declaration missing from environment: {name}"
        let axioms ← Lean.collectAxioms name
        if axioms.contains name then
          throwError "custom axiom declaration in production module: {name}"
        if axioms.contains ``sorryAx then
          throwError "production declaration contains sorry: {name}"
        for axiomName in axioms do
          unless allowedFoundationAxiom axiomName do
            throwError
              "production declaration {name} depends on nonstandard axiom: {axiomName}"
  logInfo "LightDeflection_ENVIRONMENT_AUDIT_PASS"

#print axioms LightDeflection.pointDeflection
#print axioms LightDeflection.Boundary.fullFlash
#print axioms LightDeflection.passage
#print axioms LightDeflection.SlowPhase.pointLimit
#print axioms LightDeflection.Dynamic.transmission
#print axioms LightDeflection.Dynamic.twoReadings
#print axioms LightDeflection.Dynamic.fractions
#print axioms LightDeflection.Dynamic.distantResponse
#print axioms LightDeflection.Dynamic.compact
#print axioms LightDeflection.Dynamic.dark
#print axioms LightDeflection.Dynamic.budget
#print axioms LightDeflection.Dynamic.firstDirection
#print axioms LightDeflection.Dynamic.nullEarlyRate
#print axioms LightDeflection.Dynamic.parity
#print axioms LightDeflection.Dynamic.noBias
#print axioms LightDeflection.Dynamic.finiteResponse
#print axioms LightDeflection.Dynamic.central
#print axioms LightDeflection.Dynamic.completeResponse
#print axioms LightDeflection.Dynamic.signTest
#print axioms LightDeflection.Dynamic.planeDirection
#print axioms LightDeflection.Dynamic.infiniteCarrier
#print axioms LightDeflection.Dynamic.volumeBudget
#print axioms LightDeflection.Dynamic.greenOrder
#print axioms LightDeflection.Dynamic.workDerivative
#print axioms LightDeflection.Dynamic.exitExact
#print axioms LightDeflection.Dynamic.restOfPlane
#print axioms LightDeflection.Dynamic.allPairs
#print axioms LightDeflection.Dynamic.inward
#print axioms LightDeflection.Dynamic.staticControl
#print axioms LightDeflection.Dynamic.behindTip
#print axioms LightDeflection.Dynamic.lateCriterion
#print axioms LightDeflection.Dynamic.onePlane
#print axioms LightDeflection.Dynamic.oppositeInputs
#print axioms LightDeflection.Dynamic.orientationTest
#print axioms LightDeflection.Dynamic.echoSign
#print axioms LightDeflection.Dynamic.splitLink
#print axioms LightDeflection.Dynamic.throughWindow
#print axioms LightDeflection.Dynamic.largerMargin
#print axioms LightDeflection.Dynamic.energyEstimate
#print axioms LightDeflection.Dynamic.fullDirection
#print axioms LightDeflection.Dynamic.matched
#print axioms LightDeflection.Dynamic.fullContrast
#print axioms LightDeflection.Dynamic.survivalIff
#print axioms LightDeflection.Dynamic.balanceIff
#print axioms LightDeflection.Dynamic.imbalanceOrder
#print axioms LightDeflection.Dynamic.storedGap
#print axioms LightDeflection.Dynamic.momentWindow
#print axioms LightDeflection.Dynamic.polarWindow
#print axioms LightDeflection.Dynamic.driftChanges
#print axioms LightDeflection.Dynamic.noOmission
#print axioms LightDeflection.Dynamic.fieldBalance
#print axioms LightDeflection.Dynamic.clearingLaw
#print axioms LightDeflection.Dynamic.twoRelease
#print axioms LightDeflection.Dynamic.clearedBalance
#print axioms LightDeflection.Dynamic.reversalLimit
#print axioms LightDeflection.Dynamic.persistence
#print axioms LightDeflection.Dynamic.clearedRecord
#print axioms LightDeflection.Dynamic.rearDelay
#print axioms LightDeflection.Dynamic.sameInitialChange
#print axioms LightDeflection.Dynamic.firstAreaOnly
#print axioms LightDeflection.Dynamic.differenceSum
#print axioms LightDeflection.Dynamic.changeBaseline
#print axioms LightDeflection.Dynamic.noUniversalLimit
#print axioms LightDeflection.Dynamic.pumpFades
#print axioms LightDeflection.Dynamic.pairedPassage
#print axioms LightDeflection.Dynamic.pairedDirection
#print axioms LightDeflection.Dynamic.loadSplit
#print axioms LightDeflection.Dynamic.telescoping
#print axioms LightDeflection.Dynamic.loadElimination
#print axioms LightDeflection.Dynamic.netVerdict
#print axioms LightDeflection.Dynamic.allSitesTest
#print axioms LightDeflection.Dynamic.intervalBound
#print axioms LightDeflection.Dynamic.netBound
#print axioms LightDeflection.Dynamic.finiteQuadratic
#print axioms LightDeflection.Dynamic.cannotReverseAlone
#print axioms LightDeflection.Dynamic.reducedInterval
#print axioms LightDeflection.Dynamic.sumScaled
#print axioms LightDeflection.Dynamic.finiteDrift
#print axioms LightDeflection.Dynamic.everyCutoff
#print axioms LightDeflection.Dynamic.lossFloor
#print axioms LightDeflection.Dynamic.reversalRequires
#print axioms LightDeflection.Dynamic.uniformTurn
#print axioms LightDeflection.Dynamic.sustainedRatio
#print axioms LightDeflection.Dynamic.reversalAlternative
#print axioms LightDeflection.Dynamic.weakPassage
#print axioms LightDeflection.OpticalBound.family
#print axioms LightDeflection.OpticalBound.farFamily
#print axioms LightDeflection.OpticalBound.pinnedGap
#print axioms LightDeflection.OpticalBound.impossibleShare
#print axioms LightDeflection.OpticalBound.switching
#print axioms LightDeflection.Dynamic.nativeEarlyLimit
#print axioms LightDeflection.Dynamic.oneFactorLimit
#print axioms LightDeflection.Dynamic.lateLimit
#print axioms LightDeflection.Dynamic.exactFour
#print axioms LightDeflection.Dynamic.coefficientIff
#print axioms LightDeflection.Dynamic.finiteFloor
#print axioms LightDeflection.Dynamic.costRequired
#print axioms LightDeflection.Dynamic.Flyby.complete
#print axioms LightDeflection.Dynamic.Flyby.transmission
#print axioms LightDeflection.Dynamic.Flyby.displacement
#print axioms LightDeflection.Dynamic.Flyby.wholePlane
#print axioms LightDeflection.Dynamic.Flyby.width
#print axioms LightDeflection.Dynamic.Flyby.edgeZero
#print axioms LightDeflection.Dynamic.Flyby.twoPlanes
#print axioms LightDeflection.Dynamic.Flyby.normalizedLimit
#print axioms LightDeflection.Dynamic.Flyby.boundedZero
#print axioms LightDeflection.Dynamic.Flyby.fourRequires
#print axioms LightDeflection.Dynamic.Flyby.grossSplit
#print axioms LightDeflection.Dynamic.Flyby.ReturnData.differenceLaw
#print axioms LightDeflection.Dynamic.Flyby.edgeReduction
#print axioms LightDeflection.Dynamic.Flyby.biasLaw
#print axioms LightDeflection.Dynamic.Flyby.clockSigns
#print axioms LightDeflection.Dynamic.Flyby.frontLaw
#print axioms LightDeflection.Dynamic.Flyby.changingSign
#print axioms LightDeflection.Dynamic.Flyby.frontSummable
#print axioms LightDeflection.Dynamic.Flyby.everyPlane
#print axioms LightDeflection.Dynamic.Flyby.Chain.passage
#print axioms LightDeflection.Dynamic.Flyby.layerEq
#print axioms LightDeflection.Dynamic.Flyby.fluxDichotomy
#print axioms LightDeflection.Dynamic.Flyby.centroidGrowth
#print axioms LightDeflection.Dynamic.Flyby.distantCoefficient
#print axioms LightDeflection.Dynamic.Flyby.fourIff
#print axioms LightDeflection.Dynamic.Flyby.fadingZero
#print axioms LightDeflection.Dynamic.Flyby.finiteOutput
#print axioms LightDeflection.Dynamic.Flyby.forwardCoefficient
#print axioms LightDeflection.Dynamic.Screen.pairedResponse
#print axioms LightDeflection.Dynamic.Screen.stepBound
#print axioms LightDeflection.Dynamic.Screen.noResidual
#print axioms LightDeflection.Dynamic.Screen.reversalFloor
#print axioms LightDeflection.Dynamic.Screen.converges
#print axioms LightDeflection.Dynamic.Screen.outwardTest
#print axioms LightDeflection.Dynamic.Screen.sourceOff
#print axioms LightDeflection.Dynamic.Screen.responseLimit
#print axioms LightDeflection.Dynamic.Screen.outwardLimit
#print axioms LightDeflection.Dynamic.Screen.everySign
#print axioms LightDeflection.Dynamic.Screen.signedPassage
#print axioms LightDeflection.Dynamic.Screen.profileDerivative
#print axioms LightDeflection.Dynamic.Screen.readLaw
#print axioms LightDeflection.Dynamic.Screen.firstSplit
#print axioms LightDeflection.Dynamic.Screen.axialGap
#print axioms LightDeflection.Dynamic.Screen.chiSplit
#print axioms LightDeflection.Dynamic.Memory.memory
#print axioms LightDeflection.Dynamic.Memory.envelope
#print axioms LightDeflection.Dynamic.Memory.slowKick
#print axioms LightDeflection.Dynamic.Memory.fadeIff
#print axioms LightDeflection.Dynamic.Screen.fieldLaw
#print axioms LightDeflection.Dynamic.Screen.actualLaw
#print axioms LightDeflection.Dynamic.Screen.noRapidTail
#print axioms LightDeflection.Dynamic.Screen.actualRate
#print axioms LightDeflection.Dynamic.Screen.signSeries
#print axioms LightDeflection.Dynamic.Screen.geometricSign
#print axioms LightDeflection.Dynamic.Screen.readRate
#print axioms LightDeflection.Dynamic.Screen.splitRate
#print axioms LightDeflection.Dynamic.Screen.beforeAxial
#print axioms LightDeflection.Dynamic.Screen.freeControl
#print axioms LightDeflection.Dynamic.Links.pairedSum
#print axioms LightDeflection.Dynamic.Links.allTicks
#print axioms LightDeflection.Dynamic.Links.split
#print axioms LightDeflection.Dynamic.Links.across
#print axioms LightDeflection.Dynamic.Links.crossPair
#print axioms LightDeflection.Dynamic.Links.offPair
#print axioms LightDeflection.Dynamic.Links.constants
#print axioms LightDeflection.Dynamic.Links.weakShares
#print axioms LightDeflection.Dynamic.Links.pairShare
#print axioms LightDeflection.Dynamic.Links.entrySplit
#print axioms LightDeflection.Dynamic.Links.linkComponents
#print axioms LightDeflection.Dynamic.Links.pairTotals
#print axioms LightDeflection.Dynamic.Links.measuredShares
#print axioms LightDeflection.Dynamic.Links.countPairs
#print axioms LightDeflection.Dynamic.Links.measured
#print axioms LightDeflection.Dynamic.Links.firstRest
#print axioms LightDeflection.Dynamic.Links.atCutoff
#print axioms LightDeflection.Dynamic.Links.signedTest
#print axioms LightDeflection.Dynamic.Links.reserveBounds
#print axioms LightDeflection.Dynamic.Links.required
#print axioms LightDeflection.Dynamic.Links.lasting
#print axioms LightDeflection.Dynamic.Links.centeredMove
#print axioms LightDeflection.Dynamic.Links.areaLaw
#print axioms LightDeflection.Dynamic.Links.advanceHalf
#print axioms LightDeflection.Dynamic.Links.updateLink
#print axioms LightDeflection.Dynamic.Links.thirdPair
#print axioms LightDeflection.Dynamic.Links.shapeReal
#print axioms LightDeflection.Dynamic.Links.shapeStart
#print axioms LightDeflection.Dynamic.Links.strengthSlope
#print axioms LightDeflection.Dynamic.Links.powerOrder
#print axioms LightDeflection.Dynamic.Links.forceSplit
#print axioms LightDeflection.Dynamic.Links.driveSplit
#print axioms LightDeflection.Dynamic.Links.bridge
#print axioms LightDeflection.Dynamic.Links.received
#print axioms LightDeflection.Dynamic.Links.acrossSize
#print axioms LightDeflection.Dynamic.Links.threeBridges
#print axioms LightDeflection.Dynamic.Links.impulseStep
#print axioms LightDeflection.Dynamic.Links.readingStep
#print axioms LightDeflection.Dynamic.Links.thirdWindow
#print axioms LightDeflection.Dynamic.Links.collected
#print axioms LightDeflection.Dynamic.Links.directGone
#print axioms LightDeflection.Dynamic.Links.forcedTotal
#print axioms LightDeflection.Dynamic.Links.weightedWindow
#print axioms LightDeflection.Dynamic.Links.twoTests
#print axioms LightDeflection.Dynamic.Links.thirdCost
#print axioms LightDeflection.Dynamic.Links.requiredChange
#print axioms LightDeflection.Dynamic.Links.forLaunch
#print axioms LightDeflection.Dynamic.Links.weightedSum
#print axioms LightDeflection.Dynamic.Links.capDirect
#print axioms LightDeflection.Dynamic.Links.settled
#print axioms LightDeflection.Dynamic.Links.integrated
#print axioms LightDeflection.Dynamic.Links.stays
#print axioms LightDeflection.Dynamic.Links.Collective.gatherLaw
#print axioms LightDeflection.Dynamic.Links.Collective.unpack
#print axioms LightDeflection.Dynamic.Links.Collective.onLink
#print axioms LightDeflection.Dynamic.Links.Collective.pooled
#print axioms LightDeflection.Dynamic.Links.Collective.jointFlip
#print axioms LightDeflection.Dynamic.Links.Collective.positive
#print axioms LightDeflection.Dynamic.Links.Collective.pooledCauchy
#print axioms LightDeflection.Dynamic.Links.Collective.reflectedBound
#print axioms LightDeflection.Dynamic.Links.Collective.jointBound
#print axioms LightDeflection.Dynamic.Links.Collective.zeroCap
#print axioms LightDeflection.Dynamic.Links.Collective.remaining
#print axioms LightDeflection.Dynamic.Links.Collective.centeredBound
#print axioms LightDeflection.Dynamic.Links.Collective.thirdSign
#print axioms LightDeflection.Dynamic.Links.Collective.loadSmooth
#print axioms LightDeflection.Dynamic.Links.Collective.motionSmooth
#print axioms LightDeflection.Dynamic.Links.Collective.sumSize
#print axioms LightDeflection.Dynamic.Links.Collective.deltaSize
#print axioms LightDeflection.Dynamic.Links.Collective.normalized
#print axioms LightDeflection.Dynamic.Links.Collective.firstOrderLimit
#print axioms LightDeflection.Dynamic.Links.Collective.launchLimit
#print axioms LightDeflection.Dynamic.Links.Collective.relativeLimit
#print axioms LightDeflection.Dynamic.Links.Collective.nativeThird
#print axioms LightDeflection.Dynamic.Links.Collective.squeezeRecord
#print axioms LightDeflection.Dynamic.Links.Collective.bothBounds
#print axioms LightDeflection.Dynamic.Links.Collective.lasting
#print axioms LightDeflection.Dynamic.Links.Collective.allowed
#print axioms LightDeflection.Dynamic.Links.Collective.recordEq
#print axioms LightDeflection.Dynamic.Links.Collective.recordBound
#print axioms LightDeflection.Dynamic.Links.Collective.allCutoffs
#print axioms LightDeflection.Dynamic.Links.Collective.fixedLimit
#print axioms LightDeflection.Dynamic.Links.Collective.tailTest
#print axioms LightDeflection.Dynamic.Links.Collective.obstruction
#print axioms LightDeflection.Dynamic.Links.Collective.wholeEstimate
#print axioms LightDeflection.Dynamic.Links.Collective.fieldTest
#print axioms LightDeflection.Dynamic.Links.Collective.signedLimit
#print axioms LightDeflection.Dynamic.Links.Collective.finiteSigns
#print axioms LightDeflection.Dynamic.Links.Collective.strongThird
#print axioms LightDeflection.Dynamic.Links.Collective.splitReading
#print axioms LightDeflection.Dynamic.Links.Collective.afterPrefix
#print axioms LightDeflection.Dynamic.Links.Collective.signedTail
#print axioms LightDeflection.Dynamic.Links.Collective.reversal
#print axioms LightDeflection.Dynamic.Links.Collective.retainSize
#print axioms LightDeflection.Dynamic.Links.Collective.unavoidable
#print axioms LightDeflection.Dynamic.Links.Collective.floorLimit
#print axioms LightDeflection.Dynamic.Links.Collective.universalFloor
#print axioms LightDeflection.Dynamic.Links.Collective.positiveSum
#print axioms LightDeflection.Dynamic.Links.Collective.growing
#print axioms LightDeflection.Dynamic.Links.Collective.spentLimit
#print axioms LightDeflection.Dynamic.Links.Collective.covered
#print axioms LightDeflection.Dynamic.Links.Collective.overspent
#print axioms LightDeflection.Dynamic.Links.Collective.splitRate
#print axioms LightDeflection.Dynamic.Links.Collective.fourBudget
#print axioms LightDeflection.Dynamic.Links.Collective.firstCrossing
#print axioms LightDeflection.Dynamic.Links.Collective.mustExceed
#print axioms LightDeflection.Dynamic.Links.Collective.noEarlierReserve
#print axioms LightDeflection.Dynamic.Links.Collective.recoveryNecessary
#print axioms LightDeflection.Dynamic.Flyby.Aperture.fromSmooth
#print axioms LightDeflection.Dynamic.Flyby.Aperture.gateRight
#print axioms LightDeflection.Dynamic.Flyby.Aperture.rightSub
#print axioms LightDeflection.Dynamic.Flyby.Aperture.rightScale
#print axioms LightDeflection.Dynamic.Flyby.Aperture.rightSum
#print axioms LightDeflection.Dynamic.Flyby.Aperture.streamSmooth
#print axioms LightDeflection.Dynamic.Flyby.Aperture.selectedRight
#print axioms LightDeflection.Dynamic.Flyby.Aperture.forwardRight
#print axioms LightDeflection.Dynamic.Flyby.Aperture.returnRight
#print axioms LightDeflection.Dynamic.Flyby.Aperture.rightContinuous
#print axioms LightDeflection.Dynamic.Flyby.Aperture.Reading.centerRate
#print axioms LightDeflection.Dynamic.Flyby.Aperture.Reading.secantRate
#print axioms LightDeflection.Dynamic.Flyby.Aperture.Reading.inward
#print axioms LightDeflection.Dynamic.Flyby.Aperture.Reading.outward
#print axioms LightDeflection.Dynamic.Flyby.Aperture.completeRight
#print axioms LightDeflection.Dynamic.Flyby.Aperture.rateError
#print axioms LightDeflection.Dynamic.Flyby.Aperture.directionStart
#print axioms LightDeflection.Dynamic.Flyby.Aperture.rateStart
#print axioms LightDeflection.Dynamic.Flyby.Aperture.forwardComplete
#print axioms LightDeflection.Dynamic.Flyby.Aperture.PassageRight.zeroMoment
#print axioms LightDeflection.Dynamic.Flyby.Aperture.PassageRight.bright
#print axioms LightDeflection.Dynamic.Flyby.Aperture.PassageRight.arrival
#print axioms LightDeflection.Dynamic.Flyby.Aperture.sufficient
#print axioms LightDeflection.Dynamic.Flyby.Aperture.armStep
#print axioms LightDeflection.Dynamic.Flyby.Aperture.armFloor
#print axioms LightDeflection.Dynamic.Flyby.Aperture.negativeWindow
#print axioms LightDeflection.Dynamic.Flyby.Aperture.interrupted
#print axioms LightDeflection.Dynamic.Flyby.Aperture.nearViolation
#print axioms LightDeflection.Dynamic.Flyby.Aperture.noNearBudget
#print axioms LightDeflection.Dynamic.Flyby.Aperture.nearRecovery
#print axioms LightDeflection.Dynamic.Flyby.Aperture.signedTest
#print axioms LightDeflection.Dynamic.Flyby.Aperture.blockFloor
#print axioms LightDeflection.Dynamic.Flyby.Aperture.nearBlock
#print axioms LightDeflection.Dynamic.Flyby.Aperture.farViolation
#print axioms LightDeflection.Dynamic.Flyby.Aperture.recoveryAt50
#print axioms LightDeflection.Dynamic.Flyby.bondInterior
#print axioms LightDeflection.Dynamic.Flyby.bondDownstream
#print axioms LightDeflection.Dynamic.Flyby.Carrier.vacuum
#print axioms LightDeflection.Dynamic.Flyby.Carrier.freeCarrier
#print axioms LightDeflection.Dynamic.Flyby.Carrier.kickSplit
#print axioms LightDeflection.Dynamic.Flyby.Carrier.law
#print axioms LightDeflection.Dynamic.Flyby.Carrier.total
#print axioms LightDeflection.Dynamic.Flyby.Carrier.positive
#print axioms LightDeflection.Dynamic.Flyby.Carrier.reverse
#print axioms LightDeflection.Dynamic.Flyby.Carrier.balance
#print axioms LightDeflection.Dynamic.Flyby.Carrier.vacuumBalance
#print axioms LightDeflection.Dynamic.Flyby.Carrier.emptyAmp
#print axioms LightDeflection.Dynamic.Flyby.Carrier.emptyRecord
#print axioms LightDeflection.Dynamic.Flyby.Carrier.silent
#print axioms LightDeflection.Dynamic.Flyby.Carrier.offFlow
#print axioms LightDeflection.Dynamic.Flyby.Carrier.offEnergy
#print axioms LightDeflection.Dynamic.Flyby.Carrier.cut
#print axioms LightDeflection.Dynamic.Flyby.Carrier.atSite
#print axioms LightDeflection.Dynamic.Flyby.Carrier.downstreamBalance
#print axioms LightDeflection.Dynamic.Flyby.Carrier.pairBalance
#print axioms LightDeflection.Dynamic.Flyby.Carrier.momentLaw
#print axioms LightDeflection.Dynamic.Flyby.Carrier.remoteWork
#print axioms LightDeflection.Dynamic.Flyby.Carrier.escapeEstimate
#print axioms LightDeflection.Dynamic.Flyby.Carrier.farLoss
#print axioms LightDeflection.Dynamic.Flyby.Carrier.smoothFlow
#print axioms LightDeflection.Dynamic.Flyby.Carrier.smoothNet
#print axioms LightDeflection.Dynamic.Flyby.Carrier.centered
#print axioms LightDeflection.Dynamic.Flyby.Carrier.reversal
#print axioms LightDeflection.Dynamic.Flyby.Modes.bounds
#print axioms LightDeflection.Dynamic.Flyby.Modes.directPair
#print axioms LightDeflection.Dynamic.Flyby.Modes.rotorOrder
#print axioms LightDeflection.Dynamic.Flyby.Modes.visibleNegative
#print axioms LightDeflection.Dynamic.Flyby.Modes.oppositePair
#print axioms LightDeflection.Dynamic.Flyby.Modes.four
#print axioms LightDeflection.Dynamic.Flyby.Modes.mixedOnly
#print axioms LightDeflection.Dynamic.Flyby.Modes.quartic
#print axioms LightDeflection.Dynamic.Flyby.Modes.nonzero
#print axioms LightDeflection.Dynamic.Flyby.Modes.rootCount
#print axioms LightDeflection.Dynamic.Flyby.Modes.root
#print axioms LightDeflection.Dynamic.Flyby.Modes.distinct
#print axioms LightDeflection.Dynamic.Flyby.Modes.complete
#print axioms LightDeflection.Dynamic.Flyby.Modes.base
#print axioms LightDeflection.Dynamic.Flyby.Modes.ambient
#print axioms LightDeflection.Dynamic.Flyby.Modes.diagonal
#print axioms LightDeflection.Dynamic.Flyby.Modes.launchSymbol
#print axioms LightDeflection.Dynamic.Flyby.Modes.zeroSlope
#print axioms LightDeflection.Dynamic.Flyby.Modes.launchBand
#print axioms LightDeflection.Dynamic.Flyby.Modes.spatial
#print axioms LightDeflection.Dynamic.Flyby.Modes.nativeMode
#print axioms LightDeflection.Dynamic.Flyby.Modes.forcedScore
#print axioms LightDeflection.Dynamic.Flyby.Modes.persists
#print axioms LightDeflection.Dynamic.Flyby.Modes.start
#print axioms LightDeflection.Dynamic.Flyby.Modes.launchedScore
#print axioms LightDeflection.Dynamic.Flyby.Modes.harmonicFlux
#print axioms LightDeflection.Dynamic.Flyby.Modes.shiftPositive
#print axioms LightDeflection.Dynamic.Flyby.Modes.negativeBranch
#print axioms LightDeflection.Dynamic.Flyby.Modes.positiveBranch
#print axioms LightDeflection.Dynamic.Flyby.Modes.oriented
#print axioms LightDeflection.Dynamic.Flyby.Modes.separated
#print axioms LightDeflection.Dynamic.Flyby.Modes.planeRatio
#print axioms LightDeflection.Dynamic.Flyby.Modes.crossing
#print axioms LightDeflection.Dynamic.Flyby.Modes.allLaunch
#print axioms LightDeflection.Dynamic.Flyby.Modes.interference
#print axioms LightDeflection.Dynamic.Flyby.Modes.exactTransport
#print axioms LightDeflection.Dynamic.Flyby.Modes.boundedBeats
#print axioms LightDeflection.Dynamic.Flyby.Modes.rotorUnit
#print axioms LightDeflection.Dynamic.Flyby.Modes.rotorNe
#print axioms LightDeflection.Dynamic.Flyby.Modes.jointForward
#print axioms LightDeflection.Dynamic.Flyby.Modes.nativeReadout
#print axioms LightDeflection.Dynamic.Flyby.Modes.flipMoment
#print axioms LightDeflection.Dynamic.Flyby.Modes.negMoment
#print axioms LightDeflection.Dynamic.Flyby.Modes.parityZero
#print axioms LightDeflection.Dynamic.Flyby.Modes.commonProfile
#print axioms LightDeflection.Dynamic.Flyby.Modes.lateralResponse
#print axioms LightDeflection.Dynamic.Flyby.Modes.fixedWeight
#print axioms LightDeflection.Dynamic.Flyby.Modes.traceInvariant
#print axioms LightDeflection.Dynamic.Flyby.Modes.readTone
#print axioms LightDeflection.Dynamic.Flyby.Modes.factored
#print axioms LightDeflection.Dynamic.Flyby.Modes.calibration
#print axioms LightDeflection.Dynamic.Flyby.Modes.readSum
#print axioms LightDeflection.Dynamic.Flyby.Modes.isolate
#print axioms LightDeflection.Dynamic.Flyby.Modes.referenceSelector
#print axioms LightDeflection.Dynamic.Flyby.Modes.readOdd
#print axioms LightDeflection.Dynamic.Flyby.Modes.initialParity
#print axioms LightDeflection.Dynamic.Flyby.Modes.nativeStep
#print axioms LightDeflection.Dynamic.Flyby.Modes.oddHistory
#print axioms LightDeflection.Dynamic.Flyby.Modes.coverSym
#print axioms LightDeflection.Dynamic.Flyby.Modes.offWindow
#print axioms LightDeflection.Dynamic.Flyby.Modes.fromForces
#print axioms LightDeflection.Dynamic.Flyby.Modes.zeroContrast
#print axioms LightDeflection.Dynamic.Flyby.Modes.smoothRead
#print axioms LightDeflection.Dynamic.Flyby.Modes.smoothCollected
#print axioms LightDeflection.Dynamic.Flyby.Modes.pairedInward
#print axioms LightDeflection.Dynamic.Flyby.Modes.signAt
#print axioms LightDeflection.Dynamic.Flyby.Modes.sustainedIff
#print axioms LightDeflection.Dynamic.Flyby.Modes.notchSum
#print axioms LightDeflection.Dynamic.Flyby.Modes.notchTone
#print axioms LightDeflection.Dynamic.Flyby.Modes.silentFour
#print axioms LightDeflection.Dynamic.Flyby.Modes.pulseNeedsMore
#print axioms LightDeflection.Dynamic.Flyby.Modes.springOdd
#print axioms LightDeflection.Dynamic.Flyby.Modes.gapEquation
#print axioms LightDeflection.Dynamic.Flyby.Modes.gapLaw
#print axioms LightDeflection.Dynamic.Flyby.Modes.exactImpulse
#print axioms LightDeflection.Dynamic.Flyby.Modes.clearedImpulse
#print axioms LightDeflection.Dynamic.Flyby.Modes.rawRead
#print axioms LightDeflection.Dynamic.Flyby.Modes.filteredLaw
#print axioms LightDeflection.Dynamic.Flyby.Modes.impulseRemainder
#print axioms LightDeflection.Dynamic.Flyby.Modes.nonzeroKick
#print axioms LightDeflection.Dynamic.Flyby.Modes.forcedCancellation
#print axioms LightDeflection.Dynamic.Flyby.Modes.polarizedStep
#print axioms LightDeflection.Dynamic.Flyby.Modes.speedByForce
#print axioms LightDeflection.Dynamic.Flyby.Modes.forceAtLink
#print axioms LightDeflection.Dynamic.Flyby.Modes.bondReduction
#print axioms LightDeflection.Dynamic.Flyby.Modes.planeReduction
#print axioms LightDeflection.Dynamic.Flyby.Modes.forceMoment
#print axioms LightDeflection.Dynamic.Flyby.Modes.unfiltered
#print axioms LightDeflection.Dynamic.Flyby.Modes.nativeMoment
#print axioms LightDeflection.Dynamic.Flyby.Modes.kickSpeed
#print axioms LightDeflection.Dynamic.Flyby.Modes.fromImpulse
#print axioms LightDeflection.Dynamic.Flyby.Modes.wider
#print axioms LightDeflection.Dynamic.Flyby.Modes.layerChange
#print axioms LightDeflection.Dynamic.Flyby.Modes.powerChange
#print axioms LightDeflection.Dynamic.Flyby.Modes.sideChange
#print axioms LightDeflection.Dynamic.Flyby.Modes.allSteps
#print axioms LightDeflection.Dynamic.Flyby.Modes.currentSize
#print axioms LightDeflection.Dynamic.Flyby.Modes.budgetBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.powerBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.sideBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.tailControl
#print axioms LightDeflection.Dynamic.Flyby.Modes.allLater
#print axioms LightDeflection.Dynamic.Flyby.Modes.completeReadout
#print axioms LightDeflection.Dynamic.Flyby.Modes.intervalTest
#print axioms LightDeflection.Dynamic.Flyby.Modes.separation
#print axioms LightDeflection.Dynamic.Flyby.Modes.throughPulse
#print axioms LightDeflection.Dynamic.Flyby.Modes.restGone
#print axioms LightDeflection.Dynamic.Flyby.Modes.uncertaintyGone
#print axioms LightDeflection.Dynamic.Flyby.Modes.exactTest
#print axioms LightDeflection.Dynamic.Flyby.Modes.rawSecant
#print axioms LightDeflection.Dynamic.Flyby.Modes.reversalBarrier
#print axioms LightDeflection.Dynamic.Flyby.Modes.squareCurrent
#print axioms LightDeflection.Dynamic.Flyby.Modes.linkPositive
#print axioms LightDeflection.Dynamic.Flyby.Modes.squareBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.fluxBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.commonShift
#print axioms LightDeflection.Dynamic.Flyby.Modes.staticCost
#print axioms LightDeflection.Dynamic.Flyby.Modes.fourSquare
#print axioms LightDeflection.Dynamic.Flyby.Modes.windowDiff
#print axioms LightDeflection.Dynamic.Flyby.Modes.windowLink
#print axioms LightDeflection.Dynamic.Flyby.Modes.leverBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.bandPositive
#print axioms LightDeflection.Dynamic.Flyby.Modes.coversLink
#print axioms LightDeflection.Dynamic.Flyby.Modes.bandNonneg
#print axioms LightDeflection.Dynamic.Flyby.Modes.bandOn
#print axioms LightDeflection.Dynamic.Flyby.Modes.bandCaps
#print axioms LightDeflection.Dynamic.Flyby.Modes.balanceBand
#print axioms LightDeflection.Dynamic.Flyby.Modes.mixMono
#print axioms LightDeflection.Dynamic.Flyby.Modes.mixLayer
#print axioms LightDeflection.Dynamic.Flyby.Modes.filteredBand
#print axioms LightDeflection.Dynamic.Flyby.Modes.fluxLayer
#print axioms LightDeflection.Dynamic.Flyby.Modes.rawChange
#print axioms LightDeflection.Dynamic.Flyby.Modes.filteredChange
#print axioms LightDeflection.Dynamic.Flyby.Modes.exposed
#print axioms LightDeflection.Dynamic.Flyby.Modes.releaseIff
#print axioms LightDeflection.Dynamic.Flyby.Modes.rawCap
#print axioms LightDeflection.Dynamic.Flyby.Modes.laterExposure
#print axioms LightDeflection.Dynamic.Flyby.Modes.windowCap
#print axioms LightDeflection.Dynamic.Flyby.Modes.safeTail
#print axioms LightDeflection.Dynamic.Flyby.Modes.simultaneous
#print axioms LightDeflection.Dynamic.Flyby.Modes.exactReadout
#print axioms LightDeflection.Dynamic.Flyby.Modes.marginTest
#print axioms LightDeflection.Dynamic.Flyby.Modes.sustainedBand
#print axioms LightDeflection.Dynamic.Flyby.Modes.slabCut
#print axioms LightDeflection.Dynamic.Flyby.Modes.initialDark
#print axioms LightDeflection.Dynamic.Flyby.Modes.slabIdentity
#print axioms LightDeflection.Dynamic.Flyby.Modes.storageBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.residualGone
#print axioms LightDeflection.Dynamic.Flyby.Modes.slabLimit
#print axioms LightDeflection.Dynamic.Flyby.Modes.slabSign
#print axioms LightDeflection.Dynamic.Flyby.Modes.distinguish
#print axioms LightDeflection.Dynamic.Flyby.Modes.siteFlowBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.driftStepBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.transportStep
#print axioms LightDeflection.Dynamic.Flyby.Modes.transportCap
#print axioms LightDeflection.Dynamic.Flyby.Modes.separateLimits
#print axioms LightDeflection.Dynamic.Flyby.Modes.flipSum
#print axioms LightDeflection.Dynamic.Flyby.Modes.sliceShift
#print axioms LightDeflection.Dynamic.Flyby.Modes.potentialCancel
#print axioms LightDeflection.Dynamic.Flyby.Modes.widerPair
#print axioms LightDeflection.Dynamic.Flyby.Modes.halfEq
#print axioms LightDeflection.Dynamic.Flyby.Modes.transportPair
#print axioms LightDeflection.Dynamic.Flyby.Modes.pairChange
#print axioms LightDeflection.Dynamic.Flyby.Modes.realSwap
#print axioms LightDeflection.Dynamic.Flyby.Modes.shearReverse
#print axioms LightDeflection.Dynamic.Flyby.Modes.shearInside
#print axioms LightDeflection.Dynamic.Flyby.Modes.springBracket
#print axioms LightDeflection.Dynamic.Flyby.Modes.physicalBoundary
#print axioms LightDeflection.Dynamic.Flyby.Modes.springBoundary
#print axioms LightDeflection.Dynamic.Flyby.Modes.splitLocal
#print axioms LightDeflection.Dynamic.Flyby.Modes.bracketUpdate
#print axioms LightDeflection.Dynamic.Flyby.Modes.driveLaw
#print axioms LightDeflection.Dynamic.Flyby.Modes.Serial.negative
#print axioms LightDeflection.Dynamic.Flyby.Modes.Serial.atLow
#print axioms LightDeflection.Dynamic.Flyby.Modes.Serial.upper
#print axioms LightDeflection.Dynamic.Flyby.Modes.Serial.interval
#print axioms LightDeflection.Dynamic.Flyby.Modes.Serial.settles
#print axioms LightDeflection.Dynamic.Flyby.Modes.Serial.late
#print axioms LightDeflection.Dynamic.Flyby.Modes.Serial.rate
#print axioms LightDeflection.Dynamic.Flyby.Modes.Serial.asymptotic
#print axioms LightDeflection.Dynamic.Flyby.Modes.serialBand
#print axioms LightDeflection.Dynamic.Flyby.Modes.clearFromReturns
#print axioms LightDeflection.Dynamic.Flyby.Modes.releaseRate
#print axioms LightDeflection.Dynamic.Flyby.Modes.releaseError
#print axioms LightDeflection.Dynamic.Flyby.Modes.halfBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.signedLaw
#print axioms LightDeflection.Dynamic.Flyby.Modes.clearedPair
#print axioms LightDeflection.Dynamic.Flyby.Modes.signedCap
#print axioms LightDeflection.Dynamic.Flyby.Modes.lowerTransfer
#print axioms LightDeflection.Dynamic.Flyby.Modes.signedCompletion
#print axioms LightDeflection.Dynamic.Flyby.Modes.forceTail
#print axioms LightDeflection.Dynamic.Flyby.Modes.survives
#print axioms LightDeflection.Dynamic.Flyby.Modes.zeroPair
#print axioms LightDeflection.Dynamic.Flyby.Modes.zeroControl
#print axioms LightDeflection.Dynamic.Flyby.Modes.extendMomentum
#print axioms LightDeflection.Dynamic.Flyby.Modes.stepMomentum
#print axioms LightDeflection.Dynamic.Flyby.Modes.noSpringImpulse
#print axioms LightDeflection.Dynamic.Flyby.Modes.transferLaw
#print axioms LightDeflection.Dynamic.Flyby.Modes.globalImpulse
#print axioms LightDeflection.Dynamic.Flyby.Modes.fullShift
#print axioms LightDeflection.Dynamic.Flyby.Modes.fullHalf
#print axioms LightDeflection.Dynamic.Flyby.Modes.integratedCurrent
#print axioms LightDeflection.Dynamic.Flyby.Modes.noBias
#print axioms LightDeflection.Dynamic.Flyby.Modes.identicalStart
#print axioms LightDeflection.Dynamic.Flyby.Modes.firstForceZero
#print axioms LightDeflection.Dynamic.Flyby.Modes.coast
#print axioms LightDeflection.Dynamic.Flyby.Modes.inwardImpulse
#print axioms LightDeflection.Dynamic.Flyby.Modes.measureAhead
#print axioms LightDeflection.Dynamic.Flyby.Modes.measureInward
#print axioms LightDeflection.Dynamic.Flyby.Modes.projectFlow
#print axioms LightDeflection.Dynamic.Flyby.Modes.centroidStep
#print axioms LightDeflection.Dynamic.Flyby.Modes.phaseForward
#print axioms LightDeflection.Dynamic.Flyby.Modes.forwardStart
#print axioms LightDeflection.Dynamic.Flyby.Modes.measureDepth
#print axioms LightDeflection.Dynamic.Flyby.Modes.splitCloud
#print axioms LightDeflection.Dynamic.Flyby.Modes.forwardFloor
#print axioms LightDeflection.Dynamic.Flyby.Modes.fullMotion
#print axioms LightDeflection.Dynamic.Flyby.Modes.frontLaw
#print axioms LightDeflection.Dynamic.Flyby.Modes.weightedTransfer
#print axioms LightDeflection.Dynamic.Flyby.Modes.centerEnergy
#print axioms LightDeflection.Dynamic.Flyby.Modes.launchRear
#print axioms LightDeflection.Dynamic.Flyby.Modes.coastWork
#print axioms LightDeflection.Dynamic.Flyby.Modes.zeroWorkBias
#print axioms LightDeflection.Dynamic.Flyby.Modes.momentumLimit
#print axioms LightDeflection.Dynamic.Flyby.Modes.meanMotion
#print axioms LightDeflection.Dynamic.Flyby.Modes.frontRate
#print axioms LightDeflection.Dynamic.Flyby.Modes.bearingLimit
#print axioms LightDeflection.Dynamic.Flyby.Modes.routeB
#print axioms LightDeflection.Dynamic.Flyby.Modes.capRear
#print axioms LightDeflection.Dynamic.Flyby.Modes.capFront
#print axioms LightDeflection.Dynamic.Flyby.Modes.capInward
#print axioms LightDeflection.Dynamic.Flyby.Modes.escapeFloor
#print axioms LightDeflection.Dynamic.Flyby.Modes.frontDepth
#print axioms LightDeflection.Dynamic.Flyby.Modes.directLateral
#print axioms LightDeflection.Dynamic.Flyby.Modes.movingRate
#print axioms LightDeflection.Dynamic.Flyby.Modes.movingLimit
#print axioms LightDeflection.Dynamic.Flyby.Modes.impulseHeading
#print axioms LightDeflection.Dynamic.Flyby.Modes.noSourceTurn
#print axioms LightDeflection.Dynamic.Flyby.Modes.escapeEnergy
#print axioms LightDeflection.Dynamic.Flyby.Modes.sustainedCone
#print axioms LightDeflection.Dynamic.Flyby.Modes.momentumAmbiguity
#print axioms LightDeflection.Dynamic.Flyby.Modes.visibleLink
#print axioms LightDeflection.Dynamic.Flyby.Modes.visibleEnergy
#print axioms LightDeflection.Dynamic.Flyby.Modes.liveEnergy
#print axioms LightDeflection.Dynamic.Flyby.Modes.tipEnergy
#print axioms LightDeflection.Dynamic.Flyby.Modes.liftTip
#print axioms LightDeflection.Dynamic.Flyby.Modes.strictlyForward
#print axioms LightDeflection.Dynamic.Flyby.Modes.weakForward
#print axioms LightDeflection.Dynamic.Flyby.Modes.exactExcess
#print axioms LightDeflection.Dynamic.Flyby.Modes.insideBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.signFromTransfer
#print axioms LightDeflection.Dynamic.Flyby.Modes.sustainedFromTransfer
#print axioms LightDeflection.Dynamic.Flyby.Modes.allMatterRate
#print axioms LightDeflection.Dynamic.Flyby.Modes.allOverlap
#print axioms LightDeflection.Dynamic.Flyby.Modes.slopeOrder
#print axioms LightDeflection.Dynamic.Flyby.Modes.rayNonneg
#print axioms LightDeflection.Dynamic.Flyby.Modes.rayMirror
#print axioms LightDeflection.Dynamic.Flyby.Modes.rayOff
#print axioms LightDeflection.Dynamic.Flyby.Modes.deepDark
#print axioms LightDeflection.Dynamic.Flyby.Modes.compatible
#print axioms LightDeflection.Dynamic.Flyby.Modes.firstLayer
#print axioms LightDeflection.Dynamic.Flyby.Modes.layerMatter
#print axioms LightDeflection.Dynamic.Flyby.Modes.alongBond
#print axioms LightDeflection.Dynamic.Flyby.Modes.emission
#print axioms LightDeflection.Dynamic.Flyby.Modes.thirdLayer
#print axioms LightDeflection.Dynamic.Flyby.Modes.realPaths
#print axioms LightDeflection.Dynamic.Flyby.Modes.startPaths
#print axioms LightDeflection.Dynamic.Flyby.Modes.pathDifferential
#print axioms LightDeflection.Dynamic.Flyby.Modes.powerDifferential
#print axioms LightDeflection.Dynamic.Flyby.Modes.wPos
#print axioms LightDeflection.Dynamic.Flyby.Modes.massFlip
#print axioms LightDeflection.Dynamic.Flyby.Modes.baseFlip
#print axioms LightDeflection.Dynamic.Flyby.Modes.baseFactor
#print axioms LightDeflection.Dynamic.Flyby.Modes.baseNonneg
#print axioms LightDeflection.Dynamic.Flyby.Modes.backRay
#print axioms LightDeflection.Dynamic.Flyby.Modes.pathWins
#print axioms LightDeflection.Dynamic.Flyby.Modes.pathWeak
#print axioms LightDeflection.Dynamic.Flyby.Modes.rateFlip
#print axioms LightDeflection.Dynamic.Flyby.Modes.powerWeak
#print axioms LightDeflection.Dynamic.Flyby.Modes.innerHitPos
#print axioms LightDeflection.Dynamic.Flyby.Modes.powerStrict
#print axioms LightDeflection.Dynamic.Flyby.Modes.apertureSym
#print axioms LightDeflection.Dynamic.Flyby.Modes.apertureOff
#print axioms LightDeflection.Dynamic.Flyby.Modes.apertureNonneg
#print axioms LightDeflection.Dynamic.Flyby.Modes.aperturePos
#print axioms LightDeflection.Dynamic.Flyby.Modes.sumReadArm
#print axioms LightDeflection.Dynamic.Flyby.Modes.noseRead
#print axioms LightDeflection.Dynamic.Flyby.Modes.shellLaw
#print axioms LightDeflection.Dynamic.Flyby.Modes.slopeSite
#print axioms LightDeflection.Dynamic.Flyby.Modes.slopeFull
#print axioms LightDeflection.Dynamic.Flyby.Modes.termWeak
#print axioms LightDeflection.Dynamic.Flyby.Modes.strictTerm
#print axioms LightDeflection.Dynamic.Flyby.Modes.hitInside
#print axioms LightDeflection.Dynamic.Flyby.Modes.slopePositive
#print axioms LightDeflection.Dynamic.Flyby.Modes.angularCap
#print axioms LightDeflection.Dynamic.Flyby.Modes.sublinearLag
#print axioms LightDeflection.Dynamic.Flyby.Modes.noFrontMargin
#print axioms LightDeflection.Dynamic.Flyby.Modes.tipProgress
#print axioms LightDeflection.Dynamic.Flyby.Modes.tipSpeed
#print axioms LightDeflection.Dynamic.Flyby.Modes.tipCap
#print axioms LightDeflection.Dynamic.Flyby.Modes.depthMonotone
#print axioms LightDeflection.Dynamic.Flyby.Modes.omitBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.omitTip
#print axioms LightDeflection.Dynamic.Flyby.Modes.bulkEquivalent
#print axioms LightDeflection.Dynamic.Flyby.Modes.smoothField
#print axioms LightDeflection.Dynamic.Flyby.Modes.smoothEnergy
#print axioms LightDeflection.Dynamic.Flyby.Modes.smoothMoment
#print axioms LightDeflection.Dynamic.Flyby.Modes.commonLayer
#print axioms LightDeflection.Dynamic.Flyby.Modes.straightStart
#print axioms LightDeflection.Dynamic.Flyby.Modes.combinedSlope
#print axioms LightDeflection.Dynamic.Flyby.Modes.angleSlope
#print axioms LightDeflection.Dynamic.Flyby.Modes.positiveGrowth
#print axioms LightDeflection.Dynamic.Flyby.Modes.onsetRate
#print axioms LightDeflection.Dynamic.Flyby.Modes.onsetGrowth
#print axioms LightDeflection.Dynamic.Flyby.Modes.turnThenFade
#print axioms LightDeflection.Dynamic.Flyby.Modes.tangentRecurrence
#print axioms LightDeflection.Dynamic.Flyby.Modes.fieldTangent
#print axioms LightDeflection.Dynamic.Flyby.Modes.squaredResponse
#print axioms LightDeflection.Dynamic.Flyby.Modes.responseLaw
#print axioms LightDeflection.Dynamic.Flyby.Modes.responseFull
#print axioms LightDeflection.Dynamic.Flyby.Modes.responseCombined
#print axioms LightDeflection.Dynamic.Flyby.Modes.signedBehind
#print axioms LightDeflection.Dynamic.Flyby.Modes.storedReverse
#print axioms LightDeflection.Dynamic.Flyby.Modes.storedNonneg
#print axioms LightDeflection.Dynamic.Flyby.Modes.linksBelow
#print axioms LightDeflection.Dynamic.Flyby.Modes.oneLinkBelow
#print axioms LightDeflection.Dynamic.Flyby.Modes.reverseWhole
#print axioms LightDeflection.Dynamic.Flyby.Modes.storedOff
#print axioms LightDeflection.Dynamic.Flyby.Modes.gateBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.crestOld
#print axioms LightDeflection.Dynamic.Flyby.Modes.crestOnly
#print axioms LightDeflection.Dynamic.Flyby.Modes.crestAt
#print axioms LightDeflection.Dynamic.Flyby.Modes.crestSqBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.crestSum
#print axioms LightDeflection.Dynamic.Flyby.Modes.forwardWeight
#print axioms LightDeflection.Dynamic.Flyby.Modes.endSum
#print axioms LightDeflection.Dynamic.Flyby.Modes.endSwap
#print axioms LightDeflection.Dynamic.Flyby.Modes.splitTipLink
#print axioms LightDeflection.Dynamic.Flyby.Modes.tipDecomposition
#print axioms LightDeflection.Dynamic.Flyby.Modes.threeSquares
#print axioms LightDeflection.Dynamic.Flyby.Modes.neighborToll
#print axioms LightDeflection.Dynamic.Flyby.Modes.behindWeight
#print axioms LightDeflection.Dynamic.Flyby.Modes.costBehind
#print axioms LightDeflection.Dynamic.Flyby.Modes.momentSplit
#print axioms LightDeflection.Dynamic.Flyby.Modes.energySplit
#print axioms LightDeflection.Dynamic.Flyby.Modes.tipBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.trailShare
#print axioms LightDeflection.Dynamic.Flyby.Modes.halfEnergy
#print axioms LightDeflection.Dynamic.Flyby.Modes.floorMoment
#print axioms LightDeflection.Dynamic.Flyby.Modes.comparable
#print axioms LightDeflection.Dynamic.Flyby.Modes.trailLive
#print axioms LightDeflection.Dynamic.Flyby.Modes.tailQuotient
#print axioms LightDeflection.Dynamic.Flyby.Modes.ownIff
#print axioms LightDeflection.Dynamic.Flyby.Modes.energyIff
#print axioms LightDeflection.Dynamic.Flyby.Modes.wavePositive
#print axioms LightDeflection.Dynamic.Flyby.Modes.costFlip
#print axioms LightDeflection.Dynamic.Flyby.Modes.costSquare
#print axioms LightDeflection.Dynamic.Flyby.Modes.parityPair
#print axioms LightDeflection.Dynamic.Flyby.Modes.overlapBound
#print axioms LightDeflection.Dynamic.Flyby.Modes.beltFlip
#print axioms LightDeflection.Dynamic.Flyby.Modes.beltWide
#print axioms LightDeflection.Dynamic.Flyby.Modes.sideForces
#print axioms LightDeflection.Dynamic.Flyby.Modes.costForces
#print axioms LightDeflection.Dynamic.Flyby.Modes.tailDepth
#print axioms LightDeflection.Dynamic.Flyby.Modes.beltWidth
#print axioms LightDeflection.Dynamic.Flyby.Modes.wingLower
#print axioms LightDeflection.Dynamic.Flyby.Modes.wingUpper
#print axioms LightDeflection.Dynamic.Flyby.Modes.earlySilent
#print axioms LightDeflection.Dynamic.Flyby.Modes.windowLocal
#print axioms LightDeflection.Dynamic.Flyby.Modes.windowCost
#print axioms LightDeflection.Dynamic.Flyby.Modes.lateOnly
#print axioms LightDeflection.Dynamic.Flyby.Modes.wingReverse
#print axioms LightDeflection.Dynamic.Flyby.Modes.trailCap
#print axioms LightDeflection.Dynamic.Flyby.Modes.powerNeed
#print axioms LightDeflection.Dynamic.Flyby.Modes.responseIff
#print axioms LightDeflection.Dynamic.Flyby.Modes.necessaryPower
#print axioms LightDeflection.Dynamic.Flyby.Modes.fadeExcludes
#print axioms LightDeflection.Dynamic.Flyby.Modes.advancing
#print axioms LightDeflection.Dynamic.Flyby.Modes.weakPersistence
