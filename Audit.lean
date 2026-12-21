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
  let expected : List String := ["LightDeflection", "LightDeflection.Bounds", "LightDeflection.Bundle", "LightDeflection.Controls", "LightDeflection.Flux", "LightDeflection.Optics", "LightDeflection.Phase", "LightDeflection.Point", "LightDeflection.Response", "LightDeflection.NoEinstein", "LightDeflection.EinsteinLaw", "LightDeflection.RulerResponse", "LightDeflection.Device", "LightDeflection.InhabitantReadout", "LightDeflection.FinalEquation", "LightDeflection.CalibrationClosure", "LightDeflection.EinsteinObserverRule", "LightDeflection.ChiMetricAudit",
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
    "LightDeflection.TailPersistence",
    "LightDeflection.MassScale",
    "LightDeflection.MassRelease",
    "LightDeflection.MassResponse",
    "LightDeflection.MassCurrent",
    "LightDeflection.MassCompare",
    "LightDeflection.MassSurface",
    "LightDeflection.MassControls",
    "LightDeflection.MassInertia",
    "LightDeflection.MassContinuity",
    "LightDeflection.MassCalibration",
    "LightDeflection.BodyTail",
    "LightDeflection.BodyCloud",
    "LightDeflection.BodyObstruction",
    "LightDeflection.BodyCharge",
    "LightDeflection.BodyMotion",
    "LightDeflection.BodyControl",
    "LightDeflection.BodySheet",
    "LightDeflection.BodyBeat",
    "LightDeflection.BodyQuiet",
    "LightDeflection.BodyCone",
    "LightDeflection.BodyLink",
    "LightDeflection.BodyExtension",
    "LightDeflection.BodyCore",
    "LightDeflection.BodyCalibration",
    "LightDeflection.CloudPeak",
    "LightDeflection.CloudTurn",
    "LightDeflection.CloudRotation",
    "LightDeflection.CloudFront",
    "LightDeflection.CloudLag",
    "LightDeflection.CloudTrial",
    "LightDeflection.CloudSmooth",
    "LightDeflection.CloudSlope",
    "LightDeflection.CloudLaunch",
    "LightDeflection.CloudJoint",
    "LightDeflection.CloudResponse",
    "LightDeflection.CloudRetention",
    "LightDeflection.CloudTest",
    "LightDeflection.PushSpring",
    "LightDeflection.PushLaunch",
    "LightDeflection.PushCount",
    "LightDeflection.PushDose",
    "LightDeflection.PushLink",
    "LightDeflection.PushSlope",
    "LightDeflection.PushMotion",
    "LightDeflection.PushTip",
    "LightDeflection.PushGravity",
    "LightDeflection.PushTrace",
    "LightDeflection.PushGap",
    "LightDeflection.PushInertia",
    "LightDeflection.PushRotate",
    "LightDeflection.PushPhase",
    "LightDeflection.PushProduct",
    "LightDeflection.StandardFrame",
    "LightDeflection.StandardLimit",
    "LightDeflection.SignalGap",
    "LightDeflection.SignalRate",
    "LightDeflection.SignalPlane",
    "LightDeflection.SignalSlope",
    "LightDeflection.EchoAudit",
    "LightDeflection.VacuumAudit",
    "LightDeflection.VacuumResponse",
    "LightDeflection.PulseBranch",
    "LightDeflection.PulseTones",
    "LightDeflection.PulsePeak",
    "LightDeflection.PulseNative",
    "LightDeflection.PulseFar",
    "LightDeflection.PulseArrival",
    "LightDeflection.PulsePowerCheck",
    "LightDeflection.LaunchTransfer",
    "LightDeflection.SignedPersistence",
    "LightDeflection.BranchWeights",
    "LightDeflection.ModeReadout",
    "LightDeflection.ReceiverTest",
    "LightDeflection.ForwardControl",
    "LightDeflection.LowSheet",
    "LightDeflection.GroupVelocity",
    "LightDeflection.SpeedGap",
    "LightDeflection.LowTrain",
    "LightDeflection.LowerArrival",
    "LightDeflection.EnvelopeMass",
    "LightDeflection.WholePulse",
    "LightDeflection.MatchedWidth",
    "LightDeflection.PeakLoc",
    "LightDeflection.EntranceRead",
    "LightDeflection.TimingLimit",
    "LightDeflection.ForwardRows",
    "LightDeflection.ForwardSlope",
    "LightDeflection.EntranceClock",
    "LightDeflection.FrontThreshold",
    "LightDeflection.PhaseTimer",
    "LightDeflection.MarkedEntrance",
    "LightDeflection.FrontFloor",
    "LightDeflection.Contact",
    "LightDeflection.StationClock",
    "LightDeflection.PulseMix",
    "LightDeflection.ReceiverDrive",
    "LightDeflection.WakeScore",
    "LightDeflection.PulseStation",
    "LightDeflection.ClockTest",
    "LightDeflection.Oscillation",
    "LightDeflection.SlowKick",
    "LightDeflection.BandTest",
    "LightDeflection.ClockWindow",
    "LightDeflection.ClockReading",
    "LightDeflection.RangeShot",
    "LightDeflection.DepthUpdate",
    "LightDeflection.SlabSeed",
    "LightDeflection.SlabGuard",
    "LightDeflection.TransitRecord",
    "LightDeflection.Reciprocal",
    "LightDeflection.LateWeight",
    "LightDeflection.LineRecord",
    "LightDeflection.TransitClock",
    "LightDeflection.DepthFlux",
    "LightDeflection.FluxStep",
    "LightDeflection.StripRecord",
    "LightDeflection.StripBound",
    "LightDeflection.SiteLedger",
    "LightDeflection.ExchangeWork",
    "LightDeflection.LossControl",
    "LightDeflection.CutTrace",
    "LightDeflection.CutReading",
    "LightDeflection.StationFloor",
    "LightDeflection.LaterPassage",
    "LightDeflection.TimedPassage",
    "LightDeflection.TransitTest",
    "LightDeflection.ForcePair",
    "LightDeflection.ForceDecay",
    "LightDeflection.ForceTotals",
    "LightDeflection.ForceSurvival",
    "LightDeflection.ForceRamp",
    "LightDeflection.RampTest",
    "LightDeflection.KickSample",
    "LightDeflection.KickCount",
    "LightDeflection.KickSurvival",
    "LightDeflection.RampChannel",
    "LightDeflection.RampCancel",
    "LightDeflection.RampFade",
    "LightDeflection.TailClock",
    "LightDeflection.LagTicks",
    "LightDeflection.DelayError",
    "LightDeflection.TimeMesh",
    "LightDeflection.TimeRule",
    "LightDeflection.TravelLink",
    "LightDeflection.TravelSign",
    "LightDeflection.PulseRules",
    "LightDeflection.RecordBounds",
    "LightDeflection.TipAlgebra",
    "LightDeflection.TipChain",
    "LightDeflection.TipDominance",
    "LightDeflection.DepthSilence",
    "LightDeflection.TipPlane",
    "LightDeflection.SkipStart",
    "LightDeflection.CutArrival",
    "LightDeflection.ForceStart",
    "LightDeflection.PlanarLine",
    "LightDeflection.TipRadius",
    "LightDeflection.EndTicks",
    "LightDeflection.EndMesh",
    "LightDeflection.ContactClock",
    "LightDeflection.AreaRemoval",
    "LightDeflection.OpeningTick",
    "LightDeflection.WakeSquare",
    "LightDeflection.WakeStep",
    "LightDeflection.WakePower",
    "LightDeflection.WakeImpulse",
    "LightDeflection.WakeWork",
    "LightDeflection.WakeEdge",
    "LightDeflection.WakeStore",
    "LightDeflection.WakeExterior",
    "LightDeflection.WakeLink",
    "LightDeflection.WakeAccumulation",
    "LightDeflection.WakeFade",
    "LightDeflection.WakeReserve",
    "LightDeflection.WakeBudget",
    "LightDeflection.WakeNorm",
    "LightDeflection.WakeBound",
    "LightDeflection.SupplyField",
    "LightDeflection.SupplySize",
    "LightDeflection.SupplyGreen",
    "LightDeflection.SupplyLaw",
    "LightDeflection.SupplyExit",
    "LightDeflection.SupplyRow",
    "LightDeflection.SupplySum",
    "LightDeflection.SupplyBalance",
    "LightDeflection.SupplyBounds",
    "LightDeflection.SupplyTrace",
    "LightDeflection.SupplyStart",
    "LightDeflection.SupplySign",
    "LightDeflection.SupplyIntensity",
    "LightDeflection.SupplyLayers",
    "LightDeflection.SupplyJoint",
    "LightDeflection.CyclePhase",
    "LightDeflection.CycleMatter",
    "LightDeflection.CycleResidual",
    "LightDeflection.CycleLoad",
    "LightDeflection.CyclePair",
    "LightDeflection.CycleBound",
    "LightDeflection.CycleSum",
    "LightDeflection.CycleAxis",
    "LightDeflection.CycleDrive",
    "LightDeflection.CycleInput",
    "LightDeflection.CycleSeed",
    "LightDeflection.CyclePairing",
    "LightDeflection.CycleLimit",
    "LightDeflection.CycleWindow",
    "LightDeflection.CycleStations",
    "LightDeflection.CycleTest",
    "LightDeflection.CycleSignal",
    "LightDeflection.MatchBand",
    "LightDeflection.MatchForce",
    "LightDeflection.MatchSlip",
    "LightDeflection.MatchTorque",
    "LightDeflection.MatchSource",
    "LightDeflection.MatchGrowth",
    "LightDeflection.MatchCurrent",
    "LightDeflection.MatchLayer",
    "LightDeflection.MatchMix",
    "LightDeflection.MatchFront",
    "LightDeflection.MatchRead",
    "LightDeflection.MatchArrival",
    "LightDeflection.MatchTrace",
    "LightDeflection.MatchFade",
    "LightDeflection.MatchDirection",
    "LightDeflection.MatchGuard",
    "LightDeflection.MatchPower",
    "LightDeflection.MatchCount",
    "LightDeflection.PayLaw",
    "LightDeflection.PayPrelude",
    "LightDeflection.PayStation",
    "LightDeflection.PaySplit",
    "LightDeflection.PayTail",
    "LightDeflection.PayExterior",
    "LightDeflection.PayContact",
    "LightDeflection.PayWindow",
    "LightDeflection.PaySigns",
    "LightDeflection.PayReading",
    "LightDeflection.PayLinks",
    "LightDeflection.PayMargin",
    "LightDeflection.PayInterference",
    "LightDeflection.PayVariation",
    "LightDeflection.PaySignal",
    "LightDeflection.FloorFront",
    "LightDeflection.FloorSum",
    "LightDeflection.FloorFields",
    "LightDeflection.FloorSwing",
    "LightDeflection.FloorMean",
    "LightDeflection.FloorDirection",
    "LightDeflection.FloorRest",
    "LightDeflection.FloorCount",
    "LightDeflection.FloorPulse",
    "LightDeflection.FloorInterior",
    "LightDeflection.EmptyProfile",
    "LightDeflection.EmptyBand",
    "LightDeflection.EmptyRead",
    "LightDeflection.EmptyEnergy",
    "LightDeflection.EmptyRoots",
    "LightDeflection.EmptyOptics",
    "LightDeflection.EmptySeed",
    "LightDeflection.EmptyProbe",
    "LightDeflection.EmptyForce",
    "LightDeflection.EmptyLight",
    "LightDeflection.EmptyTransfer",
    "LightDeflection.EmptyPatch",
    "LightDeflection.EmptyWindow",
    "LightDeflection.EncounterScale",
    "LightDeflection.EncounterLoad",
    "LightDeflection.EncounterReg",
    "LightDeflection.EncounterForce",
    "LightDeflection.EncounterCone",
    "LightDeflection.EncounterScan",
    "LightDeflection.EncounterAngle",
    "LightDeflection.EncounterMirror",
    "LightDeflection.EncounterLimit",
    "LightDeflection.JointMatter",
    "LightDeflection.JointLight",
    "LightDeflection.JointPhase",
    "LightDeflection.JointProbe",
    "LightDeflection.JointAngle",
    "LightDeflection.JointTest",
    "LightDeflection.JointArrival",
    "LightDeflection.JointRatio",
    "LightDeflection.JointLimit",
    "LightDeflection.BudgetLine",
    "LightDeflection.BudgetWave",
    "LightDeflection.BudgetGuard",
    "LightDeflection.BudgetSeed",
    "LightDeflection.BudgetFeed",
    "LightDeflection.BudgetEdge",
    "LightDeflection.BudgetSum",
    "LightDeflection.BudgetFade",
    "LightDeflection.BudgetMeter",
    "LightDeflection.BudgetWork",
    "LightDeflection.BudgetWhole",
    "LightDeflection.MarkerShot",
    "LightDeflection.MarkerMatch",
    "LightDeflection.MarkerInput",
    "LightDeflection.MarkerBond",
    "LightDeflection.MarkerMean",
    "LightDeflection.MarkerRead",
    "LightDeflection.MarkerDrive",
    "LightDeflection.MarkerLimit",
    "LightDeflection.MarkerDetector",
    "LightDeflection.MarkerFlow",
    "LightDeflection.PairEnd",
    "LightDeflection.PairWeights",
    "LightDeflection.PairRim",
    "LightDeflection.PairDiagonal",
    "LightDeflection.PairStep",
    "LightDeflection.PairFade",
    "LightDeflection.SignRotor",
    "LightDeflection.SignDepth",
    "LightDeflection.SignStation",
    "LightDeflection.SignScore",
    "LightDeflection.SignCarry",
    "LightDeflection.ForwardProjection",
    "LightDeflection.JointStrip",
    "LightDeflection.ReceiverPair",
    "LightDeflection.SharedRange",
    "LightDeflection.StoredPulse",
    "LightDeflection.ReturnedLoad",
    "LightDeflection.JointChannels",
    "LightDeflection.ReleaseScale",
    "LightDeflection.PassageRules",
    "LightDeflection.PushBalance",
    "LightDeflection.Transport",
    "LightDeflection.Mobility",
    "LightDeflection.Stability",
    "LightDeflection.PairReflection",
    "LightDeflection.OpticalReflection",
    "LightDeflection.Escape",
    "LightDeflection.LaunchEdge",
    "LightDeflection.CorePassage",
    "LightDeflection.MetricTransfer",
    "LightDeflection.MixedOnset",
    "LightDeflection.CoreOnset",
    "LightDeflection.CoreSplit",
    "LightDeflection.ChargeTurn",
    "LightDeflection.ChargeRecovery",
    "LightDeflection.ChargeReversal",
    "LightDeflection.CoreFit",
    "LightDeflection.Accumulated",
    "LightDeflection.SharedShear",
    "LightDeflection.ClockBend",
    "LightDeflection.OpticalGain",
    "LightDeflection.PulseResponse",
    "LightDeflection.PulseTail",
    "LightDeflection.PulseFront",
    "LightDeflection.PulseWake",
    "LightDeflection.PulsePhase",
    "LightDeflection.PulseRecord",
    "LightDeflection.PulseSlice",
    "LightDeflection.PulseRegulation",
    "LightDeflection.PulseOverlap",
    "LightDeflection.PulseInteractions",
    "LightDeflection.PulseRatio",
    "LightDeflection.PulseSource",
    "LightDeflection.PulseBounds",
    "LightDeflection.PulseGradient",
    "LightDeflection.PulseFlyby",
    "LightDeflection.PulseBalance",
    "LightDeflection.PulseDistance",
    "LightDeflection.PulseArm",
    "LightDeflection.ModeIndex",
    "LightDeflection.BranchID",
    "LightDeflection.TurnGradient",
    "LightDeflection.DirectTurn",
    "LightDeflection.PopulatedFlight",
    "LightDeflection.ChannelPassage",
    "LightDeflection.ReturnPassage",
    "LightDeflection.SignedCoefficient",
    "LightDeflection.BackgroundScale",
    "LightDeflection.MatchedResponse",
    "LightDeflection.BondCancellation"]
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
#print axioms LightDeflection.Matter.turnZero
#print axioms LightDeflection.Matter.sinLaw
#print axioms LightDeflection.Matter.pitchZero
#print axioms LightDeflection.Matter.rangeU
#print axioms LightDeflection.Matter.positiveS
#print axioms LightDeflection.Matter.Ssq
#print axioms LightDeflection.Matter.turnSlope
#print axioms LightDeflection.Matter.pitchSlope
#print axioms LightDeflection.Matter.rotorMatch
#print axioms LightDeflection.Matter.freeProbe
#print axioms LightDeflection.Matter.harmonic
#print axioms LightDeflection.Matter.lapZero
#print axioms LightDeflection.Matter.released
#print axioms LightDeflection.Matter.adjusted
#print axioms LightDeflection.Matter.commonStart
#print axioms LightDeflection.Matter.response
#print axioms LightDeflection.Matter.twoReadings
#print axioms LightDeflection.Matter.still
#print axioms LightDeflection.Matter.added
#print axioms LightDeflection.Matter.flowArea
#print axioms LightDeflection.Matter.nextArea
#print axioms LightDeflection.Matter.rawCurrent
#print axioms LightDeflection.Matter.rawZero
#print axioms LightDeflection.Matter.smallProbe
#print axioms LightDeflection.Matter.algebra
#print axioms LightDeflection.Matter.ratioBounds
#print axioms LightDeflection.Matter.distinctScale
#print axioms LightDeflection.Matter.inward
#print axioms LightDeflection.Matter.differences
#print axioms LightDeflection.Matter.farCalibration
#print axioms LightDeflection.Matter.actualMixture
#print axioms LightDeflection.Matter.needed
#print axioms LightDeflection.Matter.closedSum
#print axioms LightDeflection.Matter.surfaceLaw
#print axioms LightDeflection.Matter.againstSource
#print axioms LightDeflection.Matter.surfaceSplit
#print axioms LightDeflection.Matter.sameControl
#print axioms LightDeflection.Matter.sameDose
#print axioms LightDeflection.Matter.adjustRaw
#print axioms LightDeflection.Matter.identicalChargeTest
#print axioms LightDeflection.Matter.adjustedMeasure
#print axioms LightDeflection.Matter.surfaceFailure
#print axioms LightDeflection.Matter.covers
#print axioms LightDeflection.Matter.ambientPhase
#print axioms LightDeflection.Matter.trig
#print axioms LightDeflection.Matter.restGradient
#print axioms LightDeflection.Matter.flipped
#print axioms LightDeflection.Matter.isolated
#print axioms LightDeflection.Matter.rightZero
#print axioms LightDeflection.Matter.weight
#print axioms LightDeflection.Matter.discPos
#print axioms LightDeflection.Matter.denomStart
#print axioms LightDeflection.Matter.regularData
#print axioms LightDeflection.Matter.curve
#print axioms LightDeflection.Matter.inertia
#print axioms LightDeflection.Matter.consistency
#print axioms LightDeflection.Matter.torqueAdj
#print axioms LightDeflection.Matter.rowTorque
#print axioms LightDeflection.Matter.lapTorque
#print axioms LightDeflection.Matter.timeTorque
#print axioms LightDeflection.Matter.continuity
#print axioms LightDeflection.Matter.flowRev
#print axioms LightDeflection.Matter.transfer
#print axioms LightDeflection.Matter.releaseLaw
#print axioms LightDeflection.Matter.limitOnSurface
#print axioms LightDeflection.Matter.calibration
#print axioms LightDeflection.Matter.releaseTest
#print axioms LightDeflection.Matter.noPeak
#print axioms LightDeflection.Matter.noTail
#print axioms LightDeflection.Matter.noArea
#print axioms LightDeflection.Matter.cloudKick
#print axioms LightDeflection.Matter.cloudKickOther
#print axioms LightDeflection.Matter.straightObstruction
#print axioms LightDeflection.Matter.cloudTurns
#print axioms LightDeflection.Matter.fullMoment
#print axioms LightDeflection.Matter.offLink
#print axioms LightDeflection.Matter.excessStep
#print axioms LightDeflection.Matter.bodyConserved
#print axioms LightDeflection.Matter.momentStep
#print axioms LightDeflection.Matter.bodyVelocity
#print axioms LightDeflection.Matter.bodyAcceleration
#print axioms LightDeflection.Matter.axialForever
#print axioms LightDeflection.Matter.frozenCharge
#print axioms LightDeflection.Matter.pinnedCharge
#print axioms LightDeflection.Matter.pinnedPositive
#print axioms LightDeflection.Matter.spinZero
#print axioms LightDeflection.Matter.spinSlope
#print axioms LightDeflection.Matter.sheetSlope
#print axioms LightDeflection.Matter.sheetFlat
#print axioms LightDeflection.Matter.sheetHarmonic
#print axioms LightDeflection.Matter.beatZero
#print axioms LightDeflection.Matter.beatRate
#print axioms LightDeflection.Matter.rotorRate
#print axioms LightDeflection.Matter.rotorIncrement
#print axioms LightDeflection.Matter.silentZero
#print axioms LightDeflection.Matter.silent.add
#print axioms LightDeflection.Matter.silent.sub
#print axioms LightDeflection.Matter.silent.scale
#print axioms LightDeflection.Matter.silent.byField
#print axioms LightDeflection.Matter.quietLap
#print axioms LightDeflection.Matter.smoothP
#print axioms LightDeflection.Matter.smoothC
#print axioms LightDeflection.Matter.safeOff
#print axioms LightDeflection.Matter.quietCorrection
#print axioms LightDeflection.Matter.quietCone
#print axioms LightDeflection.Matter.cleanLink
#print axioms LightDeflection.Matter.silent.conjugate
#print axioms LightDeflection.Matter.linkRate
#print axioms LightDeflection.Matter.hasTangent
#print axioms LightDeflection.Matter.localRotor
#print axioms LightDeflection.Matter.clockMatch
#print axioms LightDeflection.Matter.coreDressed
#print axioms LightDeflection.Matter.coreAmount
#print axioms LightDeflection.Matter.coreTilts
#print axioms LightDeflection.Matter.differentialFall
#print axioms LightDeflection.Matter.sustainedSurface
#print axioms LightDeflection.Matter.stage15B
#print axioms LightDeflection.Matter.oneMore
#print axioms LightDeflection.Matter.buffer
#print axioms LightDeflection.Matter.windows
#print axioms LightDeflection.Matter.peakDeficit
#print axioms LightDeflection.Matter.densityGap
#print axioms LightDeflection.Matter.areaGap
#print axioms LightDeflection.Matter.wedgePeak
#print axioms LightDeflection.Matter.residualEquation
#print axioms LightDeflection.Matter.areaPair
#print axioms LightDeflection.Matter.scalePair
#print axioms LightDeflection.Matter.residualPair
#print axioms LightDeflection.Matter.scalarZero
#print axioms LightDeflection.Matter.forcedTurn
#print axioms LightDeflection.Matter.turnGram
#print axioms LightDeflection.Matter.turnProduct
#print axioms LightDeflection.Matter.turnCharge
#print axioms LightDeflection.Matter.transferByTurn
#print axioms LightDeflection.Matter.fixedWhenScalar
#print axioms LightDeflection.Matter.tiltNeeded
#print axioms LightDeflection.Matter.CoreEdge.glue
#print axioms LightDeflection.Matter.CoreEdge.arrives
#print axioms LightDeflection.Matter.tipBack
#print axioms LightDeflection.Matter.edgeTail
#print axioms LightDeflection.Matter.tipUncharged
#print axioms LightDeflection.Matter.edgePositive
#print axioms LightDeflection.Matter.edgeFades
#print axioms LightDeflection.Matter.chargeLag
#print axioms LightDeflection.Matter.laggedMoment
#print axioms LightDeflection.Matter.behindFront
#print axioms LightDeflection.Matter.chargeBudget
#print axioms LightDeflection.Matter.retainedCharge
#print axioms LightDeflection.Matter.splitDressed
#print axioms LightDeflection.Matter.splitDose
#print axioms LightDeflection.Matter.splitAmount
#print axioms LightDeflection.Matter.axialTrial
#print axioms LightDeflection.Matter.jointCast
#print axioms LightDeflection.Matter.jointStar
#print axioms LightDeflection.Matter.jointRe
#print axioms LightDeflection.Matter.jointIm
#print axioms LightDeflection.Matter.orbitLocal
#print axioms LightDeflection.Matter.areaJoint
#print axioms LightDeflection.Matter.adjJoint
#print axioms LightDeflection.Matter.lapJoint
#print axioms LightDeflection.Matter.densityJoint
#print axioms LightDeflection.Matter.nextJoint
#print axioms LightDeflection.Matter.smallSlope
#print axioms LightDeflection.Matter.trialWedge
#print axioms LightDeflection.Matter.oneSiteTurn
#print axioms LightDeflection.Matter.bothTurn
#print axioms LightDeflection.Matter.trialEdge
#print axioms LightDeflection.Matter.backgroundJoint
#print axioms LightDeflection.Matter.thirdJoint
#print axioms LightDeflection.Matter.trialJoint
#print axioms LightDeflection.Matter.referenceJoint
#print axioms LightDeflection.Matter.chargeJoint
#print axioms LightDeflection.Matter.positionJoint
#print axioms LightDeflection.Matter.responseJoint
#print axioms LightDeflection.Matter.flatResponse
#print axioms LightDeflection.Matter.weakAcceleration
#print axioms LightDeflection.Matter.pinnedLimit
#print axioms LightDeflection.Matter.concentrated
#print axioms LightDeflection.Matter.coreRemains
#print axioms LightDeflection.Matter.stage15C
#print axioms LightDeflection.Matter.belowSurface
#print axioms LightDeflection.Matter.springTorque
#print axioms LightDeflection.Matter.springBalance
#print axioms LightDeflection.Matter.separationStep
#print axioms LightDeflection.Matter.separation
#print axioms LightDeflection.Matter.smoothSpring
#print axioms LightDeflection.Matter.pairDressed
#print axioms LightDeflection.Matter.followPair
#print axioms LightDeflection.Matter.bathMatter
#print axioms LightDeflection.Matter.popPositive
#print axioms LightDeflection.Matter.uniqueStep
#print axioms LightDeflection.Matter.singleTransfer
#print axioms LightDeflection.Matter.firstStill
#print axioms LightDeflection.Matter.counts
#print axioms LightDeflection.Matter.shortCenter
#print axioms LightDeflection.Matter.matterGain
#print axioms LightDeflection.Matter.cloudGain
#print axioms LightDeflection.Matter.matterStart
#print axioms LightDeflection.Matter.cloudStart
#print axioms LightDeflection.Matter.together
#print axioms LightDeflection.Matter.offPair
#print axioms LightDeflection.Matter.noOuter
#print axioms LightDeflection.Matter.phasor
#print axioms LightDeflection.Matter.onPair
#print axioms LightDeflection.Matter.onLink
#print axioms LightDeflection.Matter.popZero
#print axioms LightDeflection.Matter.linkBase
#print axioms LightDeflection.Matter.mobile
#print axioms LightDeflection.Matter.loadContinuous
#print axioms LightDeflection.Matter.linkResponse
#print axioms LightDeflection.Matter.normalizedResponse
#print axioms LightDeflection.Matter.chargePair
#print axioms LightDeflection.Matter.positiveDose
#print axioms LightDeflection.Matter.dynamics
#print axioms LightDeflection.Matter.freeSpeed
#print axioms LightDeflection.Matter.sourceSlope
#print axioms LightDeflection.Matter.sourceFreePush
#print axioms LightDeflection.Matter.startingRest
#print axioms LightDeflection.Matter.passAxial
#print axioms LightDeflection.Matter.beyond
#print axioms LightDeflection.Matter.lateFree
#print axioms LightDeflection.Matter.lateBath
#print axioms LightDeflection.Matter.frontAll
#print axioms LightDeflection.Matter.frontAmplitude
#print axioms LightDeflection.Matter.radialLink
#print axioms LightDeflection.Matter.nearer
#print axioms LightDeflection.Matter.calibrated
#print axioms LightDeflection.Matter.inwardRelease
#print axioms LightDeflection.Matter.tipProjection
#print axioms LightDeflection.Matter.tipRead
#print axioms LightDeflection.Matter.pairFront
#print axioms LightDeflection.Matter.farTrace
#print axioms LightDeflection.Matter.spinGap
#print axioms LightDeflection.Matter.mismatchLaw
#print axioms LightDeflection.Matter.recurrentMismatch
#print axioms LightDeflection.Matter.mismatchTail
#print axioms LightDeflection.Matter.onlyDifference
#print axioms LightDeflection.Matter.impulseSize
#print axioms LightDeflection.Matter.minimumPush
#print axioms LightDeflection.Matter.resistanceLaw
#print axioms LightDeflection.Matter.optimalKick
#print axioms LightDeflection.Matter.sameStart
#print axioms LightDeflection.Matter.rotatedW
#print axioms LightDeflection.Matter.unitLocal
#print axioms LightDeflection.Matter.sameFree
#print axioms LightDeflection.Matter.isRotation
#print axioms LightDeflection.Matter.rotatedPair
#print axioms LightDeflection.Matter.phaseLaw
#print axioms LightDeflection.Matter.controlTest
#print axioms LightDeflection.Matter.identicalFreeTrial
#print axioms LightDeflection.Matter.releaseSigns
#print axioms LightDeflection.Matter.variedDressed
#print axioms LightDeflection.Matter.variedLocal
#print axioms LightDeflection.Matter.variedArea
#print axioms LightDeflection.Matter.variedTogether
#print axioms LightDeflection.Matter.productLaw
#print axioms LightDeflection.Matter.productCalibration
#print axioms LightDeflection.Matter.oppositeRelease
#print axioms LightDeflection.Standard.localRadar
#print axioms LightDeflection.Standard.localScales
#print axioms LightDeflection.Standard.zeroDent
#print axioms LightDeflection.Standard.pointStandard
#print axioms LightDeflection.Standard.scaledDent
#print axioms LightDeflection.Standard.transfer
#print axioms LightDeflection.Standard.channels
#print axioms LightDeflection.Standard.pointScales
#print axioms LightDeflection.Standard.distantStandard
#print axioms LightDeflection.Standard.differentRulers
#print axioms LightDeflection.Standard.distinctScaling
#print axioms LightDeflection.Dynamic.Flyby.Modes.labGap
#print axioms LightDeflection.Dynamic.Flyby.Modes.labStep
#print axioms LightDeflection.Dynamic.Flyby.Modes.noSlowLabPhase
#print axioms LightDeflection.Dynamic.Flyby.Modes.timeFloor
#print axioms LightDeflection.Dynamic.Flyby.Modes.bondRate
#print axioms LightDeflection.Dynamic.Flyby.Modes.fineRate
#print axioms LightDeflection.Dynamic.Flyby.Modes.planeExists
#print axioms LightDeflection.Dynamic.Flyby.Modes.profileRatio
#print axioms LightDeflection.Dynamic.Flyby.Modes.planeAt
#print axioms LightDeflection.Dynamic.Flyby.Modes.diagonalBand
#print axioms LightDeflection.Dynamic.Flyby.Modes.allPlanes
#print axioms LightDeflection.Dynamic.Flyby.Modes.planeRate
#print axioms LightDeflection.Dynamic.Flyby.Modes.planeEnergy
#print axioms LightDeflection.Dynamic.Flyby.Modes.noPositiveRate
#print axioms LightDeflection.Dynamic.Flyby.Modes.moveOrigin
#print axioms LightDeflection.Dynamic.Flyby.Modes.shiftRegular
#print axioms LightDeflection.Dynamic.Flyby.Modes.allSlopes
#print axioms LightDeflection.Dynamic.Flyby.Modes.diagonalSlope
#print axioms LightDeflection.Shortcuts.echoSlope
#print axioms LightDeflection.Shortcuts.echoAcceleration
#print axioms LightDeflection.Shortcuts.echoNative
#print axioms LightDeflection.Shortcuts.speedBias
#print axioms LightDeflection.Shortcuts.commonLimits
#print axioms LightDeflection.Shortcuts.slowDelay
#print axioms LightDeflection.Shortcuts.residualExample
#print axioms LightDeflection.Shortcuts.timedComparison
#print axioms LightDeflection.Shortcuts.removal
#print axioms LightDeflection.Shortcuts.noVacuumReplacement
#print axioms LightDeflection.Shortcuts.flatVacuum
#print axioms LightDeflection.Shortcuts.quietBonds
#print axioms LightDeflection.Shortcuts.quietTransverse
#print axioms LightDeflection.Shortcuts.zeroPower
#print axioms LightDeflection.Shortcuts.quietEnergy
#print axioms LightDeflection.Shortcuts.vacuumMoment
#print axioms LightDeflection.PulseSpeed.highExists
#print axioms LightDeflection.PulseSpeed.coeff
#print axioms LightDeflection.PulseSpeed.quad
#print axioms LightDeflection.PulseSpeed.branchBase
#print axioms LightDeflection.PulseSpeed.branchLaw
#print axioms LightDeflection.PulseSpeed.positiveDelay
#print axioms LightDeflection.PulseSpeed.blendStep
#print axioms LightDeflection.PulseSpeed.stackStep
#print axioms LightDeflection.PulseSpeed.stackRead
#print axioms LightDeflection.PulseSpeed.circleTimes
#print axioms LightDeflection.PulseSpeed.circlePow
#print axioms LightDeflection.PulseSpeed.circleNorm
#print axioms LightDeflection.PulseSpeed.toneExists
#print axioms LightDeflection.PulseSpeed.carrierNorm
#print axioms LightDeflection.PulseSpeed.trainLaws
#print axioms LightDeflection.PulseSpeed.offsetLimit
#print axioms LightDeflection.PulseSpeed.translation
#print axioms LightDeflection.PulseSpeed.chord
#print axioms LightDeflection.PulseSpeed.shapeIdentity
#print axioms LightDeflection.PulseSpeed.localized
#print axioms LightDeflection.PulseSpeed.peak
#print axioms LightDeflection.PulseSpeed.lapDeriv
#print axioms LightDeflection.PulseSpeed.adjDeriv
#print axioms LightDeflection.PulseSpeed.nativeLinear
#print axioms LightDeflection.PulseSpeed.seedBase
#print axioms LightDeflection.PulseSpeed.shotLinear
#print axioms LightDeflection.PulseSpeed.finiteShot
#print axioms LightDeflection.PulseSpeed.inside
#print axioms LightDeflection.PulseSpeed.finiteRead
#print axioms LightDeflection.PulseSpeed.bathLimit
#print axioms LightDeflection.PulseSpeed.shiftedSeed
#print axioms LightDeflection.PulseSpeed.seedContinuous
#print axioms LightDeflection.PulseSpeed.runContinuous
#print axioms LightDeflection.PulseSpeed.farRead
#print axioms LightDeflection.PulseSpeed.detector
#print axioms LightDeflection.PulseSpeed.meshSmall
#print axioms LightDeflection.PulseSpeed.sampleLimit
#print axioms LightDeflection.PulseSpeed.siteLimit
#print axioms LightDeflection.PulseSpeed.arrived
#print axioms LightDeflection.PulseSpeed.uniqueCarrier
#print axioms LightDeflection.PulseSpeed.transit
#print axioms LightDeflection.PulseSpeed.powerScale
#print axioms LightDeflection.PulseSpeed.powerLimit
#print axioms LightDeflection.PulseSpeed.depthAt
#print axioms LightDeflection.PulseSpeed.gainPositive
#print axioms LightDeflection.PulseSpeed.phaseStep
#print axioms LightDeflection.PulseSpeed.frameLimit
#print axioms LightDeflection.PulseSpeed.energyEnvelope
#print axioms LightDeflection.PulseSpeed.weakFrame
#print axioms LightDeflection.PulseSpeed.weakPower
#print axioms LightDeflection.PulseSpeed.farPower
#print axioms LightDeflection.PulseSpeed.energyDetector
#print axioms LightDeflection.MaxwellReuse.incident
#print axioms LightDeflection.MaxwellReuse.timedLaunch
#print axioms LightDeflection.MaxwellReuse.vacPhase
#print axioms LightDeflection.MaxwellReuse.phaseSum
#print axioms LightDeflection.MaxwellReuse.weightStep
#print axioms LightDeflection.MaxwellReuse.shifted
#print axioms LightDeflection.MaxwellReuse.springSum
#print axioms LightDeflection.MaxwellReuse.rawStep
#print axioms LightDeflection.MaxwellReuse.firstTwo
#print axioms LightDeflection.MaxwellReuse.thirdLayer
#print axioms LightDeflection.MaxwellReuse.unitParts
#print axioms LightDeflection.MaxwellReuse.alphaBounds
#print axioms LightDeflection.MaxwellReuse.betaBounds
#print axioms LightDeflection.MaxwellReuse.phaseBounds
#print axioms LightDeflection.MaxwellReuse.highCos
#print axioms LightDeflection.MaxwellReuse.turned
#print axioms LightDeflection.MaxwellReuse.scoreStart
#print axioms LightDeflection.MaxwellReuse.scoreTurn
#print axioms LightDeflection.MaxwellReuse.turnNorm
#print axioms LightDeflection.MaxwellReuse.largeRotation
#print axioms LightDeflection.MaxwellReuse.firstCorrection
#print axioms LightDeflection.MaxwellReuse.firstSurvives
#print axioms LightDeflection.MaxwellReuse.absoluteFails
#print axioms LightDeflection.MaxwellReuse.signedSurvival
#print axioms LightDeflection.MaxwellReuse.homogeneous
#print axioms LightDeflection.MaxwellReuse.controlSurvival
#print axioms LightDeflection.MaxwellReuse.smallCoeffs
#print axioms LightDeflection.MaxwellReuse.lowExists
#print axioms LightDeflection.MaxwellReuse.highRatio
#print axioms LightDeflection.MaxwellReuse.lowRatio
#print axioms LightDeflection.MaxwellReuse.largeWeight
#print axioms LightDeflection.MaxwellReuse.lowIm
#print axioms LightDeflection.MaxwellReuse.smallWeight
#print axioms LightDeflection.MaxwellReuse.ratioRows
#print axioms LightDeflection.MaxwellReuse.ownResponse
#print axioms LightDeflection.MaxwellReuse.rejectOther
#print axioms LightDeflection.MaxwellReuse.normalizedSize
#print axioms LightDeflection.MaxwellReuse.initialSize
#print axioms LightDeflection.MaxwellReuse.labNorm
#print axioms LightDeflection.MaxwellReuse.launchOrder
#print axioms LightDeflection.MaxwellReuse.newSample
#print axioms LightDeflection.MaxwellReuse.entryOrder
#print axioms LightDeflection.MaxwellReuse.firstSamples
#print axioms LightDeflection.MaxwellReuse.sampleNorm
#print axioms LightDeflection.MaxwellReuse.receiverOrder
#print axioms LightDeflection.MaxwellReuse.normalizedLaw
#print axioms LightDeflection.MaxwellReuse.shiftLaw
#print axioms LightDeflection.MaxwellReuse.reversalCost
#print axioms LightDeflection.MaxwellReuse.highSignal
#print axioms LightDeflection.MaxwellReuse.controlValue
#print axioms LightDeflection.MaxwellReuse.controlOrder
#print axioms LightDeflection.MaxwellReuse.fluxSplit
#print axioms LightDeflection.MaxwellReuse.forwardControl
#print axioms LightDeflection.MaxwellReuse.received
#print axioms LightDeflection.MaxwellReuse.passage
#print axioms LightDeflection.PulseComparison.stiffnessForm
#print axioms LightDeflection.PulseComparison.stiff
#print axioms LightDeflection.PulseComparison.rowIdentities
#print axioms LightDeflection.PulseComparison.plusBase
#print axioms LightDeflection.PulseComparison.lowLaw
#print axioms LightDeflection.PulseComparison.slopeBounds
#print axioms LightDeflection.PulseComparison.derivativeRow
#print axioms LightDeflection.PulseComparison.speedLaw
#print axioms LightDeflection.PulseComparison.lowSpeed
#print axioms LightDeflection.PulseComparison.highSpeed
#print axioms LightDeflection.PulseComparison.imRange
#print axioms LightDeflection.PulseComparison.shiftReal
#print axioms LightDeflection.PulseComparison.lowBound
#print axioms LightDeflection.PulseComparison.highBound
#print axioms LightDeflection.PulseComparison.twiceAsFast
#print axioms LightDeflection.PulseComparison.lowToneExists
#print axioms LightDeflection.PulseComparison.lowCarrierNorm
#print axioms LightDeflection.PulseComparison.lowTrainLaws
#print axioms LightDeflection.PulseComparison.lowOffsetLimit
#print axioms LightDeflection.PulseComparison.lowTranslation
#print axioms LightDeflection.PulseComparison.lowPeak
#print axioms LightDeflection.PulseComparison.lowDetector
#print axioms LightDeflection.PulseComparison.lowArrived
#print axioms LightDeflection.PulseComparison.lowTransit
#print axioms LightDeflection.PulseComparison.profileBound
#print axioms LightDeflection.PulseComparison.profileCont
#print axioms LightDeflection.PulseComparison.profileFinite
#print axioms LightDeflection.PulseComparison.areaPos
#print axioms LightDeflection.PulseComparison.delayShift
#print axioms LightDeflection.PulseComparison.halfArea
#print axioms LightDeflection.PulseComparison.areaRange
#print axioms LightDeflection.PulseComparison.wholeWeights
#print axioms LightDeflection.PulseComparison.pulseArea
#print axioms LightDeflection.PulseComparison.stronger
#print axioms LightDeflection.PulseComparison.linkGap
#print axioms LightDeflection.PulseComparison.weightedArea
#print axioms LightDeflection.PulseComparison.currentComparison
#print axioms LightDeflection.PulseComparison.highFloor
#print axioms LightDeflection.PulseComparison.lowCeiling
#print axioms LightDeflection.PulseComparison.speedRange
#print axioms LightDeflection.PulseComparison.spatialArea
#print axioms LightDeflection.PulseComparison.widthDominance
#print axioms LightDeflection.PulseComparison.matchedPair
#print axioms LightDeflection.PulseComparison.peakNear
#print axioms LightDeflection.PulseComparison.measuredSpeed
#print axioms LightDeflection.PulseComparison.spatialScale
#print axioms LightDeflection.PulseComparison.pairFits
#print axioms LightDeflection.PulseComparison.peakExists
#print axioms LightDeflection.EntranceTiming.planeTurn
#print axioms LightDeflection.EntranceTiming.patchMatch
#print axioms LightDeflection.EntranceTiming.turns
#print axioms LightDeflection.EntranceTiming.incidentExact
#print axioms LightDeflection.EntranceTiming.maxwellValue
#print axioms LightDeflection.EntranceTiming.sinForm
#print axioms LightDeflection.EntranceTiming.rateLimit
#print axioms LightDeflection.EntranceTiming.launchLimit
#print axioms LightDeflection.EntranceTiming.atLaunch
#print axioms LightDeflection.EntranceTiming.rows
#print axioms LightDeflection.EntranceTiming.stiffnessBounds
#print axioms LightDeflection.EntranceTiming.lowerMix
#print axioms LightDeflection.EntranceTiming.forwardWeight
#print axioms LightDeflection.EntranceTiming.derivativeBalance
#print axioms LightDeflection.EntranceTiming.velocityBound
#print axioms LightDeflection.EntranceTiming.refinedSlope
#print axioms LightDeflection.EntranceTiming.launchClock
#print axioms LightDeflection.EntranceTiming.beforeArrival
#print axioms LightDeflection.EntranceTiming.controlClock
#print axioms LightDeflection.EntranceTiming.convertedSlope
#print axioms LightDeflection.EntranceTiming.thresholdLoss
#print axioms LightDeflection.EntranceTiming.lateDetection
#print axioms LightDeflection.EntranceTiming.freqPositive
#print axioms LightDeflection.EntranceTiming.stepWindow
#print axioms LightDeflection.EntranceTiming.durationLimit
#print axioms LightDeflection.EntranceTiming.guard
#print axioms LightDeflection.EntranceTiming.timedVacuum
#print axioms LightDeflection.EntranceTiming.covered
#print axioms LightDeflection.EntranceTiming.markLaw
#print axioms LightDeflection.EntranceTiming.firstMark
#print axioms LightDeflection.EntranceTiming.measuredTransit
#print axioms LightDeflection.Receiver.inverseStep
#print axioms LightDeflection.Receiver.contact
#print axioms LightDeflection.Receiver.timeBefore
#print axioms LightDeflection.Receiver.firstCross
#print axioms LightDeflection.Receiver.tracking
#print axioms LightDeflection.Receiver.channelNorm
#print axioms LightDeflection.Receiver.comparison
#print axioms LightDeflection.Receiver.drives
#print axioms LightDeflection.Receiver.signalBounds
#print axioms LightDeflection.Receiver.outside
#print axioms LightDeflection.Receiver.interval
#print axioms LightDeflection.Receiver.compareLater
#print axioms LightDeflection.Receiver.endpoint
#print axioms LightDeflection.Receiver.residualBounds
#print axioms LightDeflection.Receiver.Shot.positive
#print axioms LightDeflection.Receiver.Shot.rangeLaw
#print axioms LightDeflection.Receiver.Shot.litPath
#print axioms LightDeflection.Receiver.Shot.timeMono
#print axioms LightDeflection.Receiver.Shot.firstBand
#print axioms LightDeflection.Receiver.Shot.trail
#print axioms LightDeflection.Receiver.tiny
#print axioms LightDeflection.Receiver.thresholdTest
#print axioms LightDeflection.Receiver.beforeLimit
#print axioms LightDeflection.Receiver.speedTest
#print axioms LightDeflection.Receiver.abel
#print axioms LightDeflection.Receiver.gapBound
#print axioms LightDeflection.Receiver.gapPair
#print axioms LightDeflection.Receiver.separation
#print axioms LightDeflection.Receiver.smallTurn
#print axioms LightDeflection.Receiver.suppressed
#print axioms LightDeflection.Receiver.requiredChange
#print axioms LightDeflection.Receiver.realGap
#print axioms LightDeflection.Receiver.band
#print axioms LightDeflection.Receiver.varyingNecessary
#print axioms LightDeflection.Receiver.noAccumulation
#print axioms LightDeflection.Receiver.coherent
#print axioms LightDeflection.Receiver.cleanTicks
#print axioms LightDeflection.Receiver.clockSplit
#print axioms LightDeflection.Receiver.clockRatio
#print axioms LightDeflection.Receiver.windowResponse
#print axioms LightDeflection.Receiver.matchedDuration
#print axioms LightDeflection.Receiver.stableIndex
#print axioms LightDeflection.Receiver.levelContinuous
#print axioms LightDeflection.Receiver.indexSlope
#print axioms LightDeflection.Receiver.clockRegular
#print axioms LightDeflection.Receiver.eventSlope
#print axioms LightDeflection.Receiver.countLimit
#print axioms LightDeflection.Receiver.inBox
#print axioms LightDeflection.Receiver.onAxis
#print axioms LightDeflection.Receiver.scaledInterval
#print axioms LightDeflection.Receiver.unlit
#print axioms LightDeflection.Receiver.compress
#print axioms LightDeflection.Receiver.stepExact
#print axioms LightDeflection.Receiver.exactOrbit
#print axioms LightDeflection.Receiver.uniformControl
#print axioms LightDeflection.Receiver.initialSlab
#print axioms LightDeflection.Receiver.exactInside
#print axioms LightDeflection.Receiver.stationExact
#print axioms LightDeflection.Receiver.powerBounds
#print axioms LightDeflection.Receiver.powerPositive
#print axioms LightDeflection.Receiver.powerSmooth
#print axioms LightDeflection.Receiver.passageFinite
#print axioms LightDeflection.Receiver.stampSmooth
#print axioms LightDeflection.Receiver.stampAt
#print axioms LightDeflection.Receiver.flipClock
#print axioms LightDeflection.Receiver.flipPair
#print axioms LightDeflection.Receiver.reciprocal
#print axioms LightDeflection.Receiver.bothRecorded
#print axioms LightDeflection.Receiver.silentPower
#print axioms LightDeflection.Receiver.splitWeight
#print axioms LightDeflection.Receiver.prefixGone
#print axioms LightDeflection.Receiver.shortWindowFails
#print axioms LightDeflection.Receiver.powerExact
#print axioms LightDeflection.Receiver.clockExact
#print axioms LightDeflection.Receiver.stationReduction
#print axioms LightDeflection.Receiver.stampParts
#print axioms LightDeflection.Receiver.legParts
#print axioms LightDeflection.Receiver.betweenTimes
#print axioms LightDeflection.Receiver.pairFlip
#print axioms LightDeflection.Receiver.layerSum
#print axioms LightDeflection.Receiver.divergence
#print axioms LightDeflection.Receiver.axisDepth
#print axioms LightDeflection.Receiver.fluxStep
#print axioms LightDeflection.Receiver.stripStep
#print axioms LightDeflection.Receiver.stripRecord
#print axioms LightDeflection.Receiver.initialQuiet
#print axioms LightDeflection.Receiver.stripBounds
#print axioms LightDeflection.Receiver.matched
#print axioms LightDeflection.Receiver.paid
#print axioms LightDeflection.Receiver.gross
#print axioms LightDeflection.Receiver.siteLedger
#print axioms LightDeflection.Receiver.conversion
#print axioms LightDeflection.Receiver.conversionSum
#print axioms LightDeflection.Receiver.workBound
#print axioms LightDeflection.Receiver.singleLoss
#print axioms LightDeflection.Receiver.totalLoss
#print axioms LightDeflection.Receiver.signedCost
#print axioms LightDeflection.Receiver.cancelled
#print axioms LightDeflection.Receiver.cutIdentity
#print axioms LightDeflection.Receiver.separate
#print axioms LightDeflection.Receiver.directSum
#print axioms LightDeflection.Receiver.oneSample
#print axioms LightDeflection.Receiver.certRead
#print axioms LightDeflection.Receiver.witnessPositive
#print axioms LightDeflection.Receiver.lowerExit
#print axioms LightDeflection.Receiver.bothFloors
#print axioms LightDeflection.Receiver.lateFloor
#print axioms LightDeflection.Receiver.fromScore
#print axioms LightDeflection.Receiver.passageTest
#print axioms LightDeflection.Receiver.firstGapPos
#print axioms LightDeflection.Receiver.lagBounds
#print axioms LightDeflection.Receiver.onsetTime
#print axioms LightDeflection.Receiver.splitTime
#print axioms LightDeflection.Receiver.positiveLimit
#print axioms LightDeflection.Receiver.transitTest
#print axioms LightDeflection.Receiver.shortRejected
#print axioms LightDeflection.Receiver.pairBounds
#print axioms LightDeflection.Receiver.shiftedPower
#print axioms LightDeflection.Receiver.noiseGone
#print axioms LightDeflection.Receiver.massBounds
#print axioms LightDeflection.Receiver.lateEq
#print axioms LightDeflection.Receiver.scaledPair
#print axioms LightDeflection.Receiver.forceIff
#print axioms LightDeflection.Receiver.projectedSum
#print axioms LightDeflection.Receiver.rampSum
#print axioms LightDeflection.Receiver.projectedBound
#print axioms LightDeflection.Receiver.rampFloor
#print axioms LightDeflection.Receiver.oneProjection
#print axioms LightDeflection.Receiver.rampTest
#print axioms LightDeflection.Receiver.singleDrive
#print axioms LightDeflection.Receiver.stepKick
#print axioms LightDeflection.Receiver.atSeed
#print axioms LightDeflection.Receiver.kickBudget
#print axioms LightDeflection.Receiver.countLower
#print axioms LightDeflection.Receiver.kickLower
#print axioms LightDeflection.Receiver.manyKicks
#print axioms LightDeflection.Receiver.kickNonzero
#print axioms LightDeflection.Receiver.probeDriven
#print axioms LightDeflection.Receiver.projectedChannel
#print axioms LightDeflection.Receiver.channelSum
#print axioms LightDeflection.Receiver.trackSeed
#print axioms LightDeflection.Receiver.rampBound
#print axioms LightDeflection.Receiver.smallRamp
#print axioms LightDeflection.Receiver.rampVanishes
#print axioms LightDeflection.Receiver.tickExact
#print axioms LightDeflection.Receiver.waitingBounds
#print axioms LightDeflection.Receiver.partialTicks
#print axioms LightDeflection.Receiver.tickMoment
#print axioms LightDeflection.Receiver.lagTicks
#print axioms LightDeflection.Receiver.fractionBounds
#print axioms LightDeflection.Receiver.oneError
#print axioms LightDeflection.Receiver.tickDifference
#print axioms LightDeflection.Receiver.resample
#print axioms LightDeflection.Receiver.commonScale
#print axioms LightDeflection.Receiver.meshBound
#print axioms LightDeflection.Receiver.shiftLimit
#print axioms LightDeflection.Receiver.ordering
#print axioms LightDeflection.Receiver.repeatable
#print axioms LightDeflection.Receiver.directStep
#print axioms LightDeflection.Receiver.directTrace
#print axioms LightDeflection.Receiver.passesIff
#print axioms LightDeflection.Receiver.startQuiet
#print axioms LightDeflection.Receiver.travelSquare
#print axioms LightDeflection.Receiver.directionTest
#print axioms LightDeflection.Receiver.detected
#print axioms LightDeflection.Receiver.pulseRules
#print axioms LightDeflection.Receiver.lateMinimum
#print axioms LightDeflection.Receiver.speedError
#print axioms LightDeflection.Receiver.sqCap
#print axioms LightDeflection.Receiver.componentCap
#print axioms LightDeflection.Receiver.splitCross
#print axioms LightDeflection.Receiver.turnCross
#print axioms LightDeflection.Receiver.gainTurn
#print axioms LightDeflection.Receiver.safeTurn
#print axioms LightDeflection.Receiver.stepTip
#print axioms LightDeflection.Receiver.backStation
#print axioms LightDeflection.Receiver.seedMatter
#print axioms LightDeflection.Receiver.inputCap
#print axioms LightDeflection.Receiver.tipPair
#print axioms LightDeflection.Receiver.dominates
#print axioms LightDeflection.Receiver.frontNonzero
#print axioms LightDeflection.Receiver.firstTurn
#print axioms LightDeflection.Receiver.frontDrop
#print axioms LightDeflection.Receiver.quietStart
#print axioms LightDeflection.Receiver.lineQuiet
#print axioms LightDeflection.Receiver.directQuiet
#print axioms LightDeflection.Receiver.tipValue
#print axioms LightDeflection.Receiver.beforeTip
#print axioms LightDeflection.Receiver.positiveEdge
#print axioms LightDeflection.Receiver.skipStart
#print axioms LightDeflection.Receiver.startBoundary
#print axioms LightDeflection.Receiver.edgeLower
#print axioms LightDeflection.Receiver.contactFlow
#print axioms LightDeflection.Receiver.priorEmpty
#print axioms LightDeflection.Receiver.kickAtFront
#print axioms LightDeflection.Receiver.seedKick
#print axioms LightDeflection.Receiver.earlyZero
#print axioms LightDeflection.Receiver.planeSeed
#print axioms LightDeflection.Receiver.planeStep
#print axioms LightDeflection.Receiver.planarRun
#print axioms LightDeflection.Receiver.planarClock
#print axioms LightDeflection.Receiver.axialDecay
#print axioms LightDeflection.Receiver.axisNorm
#print axioms LightDeflection.Receiver.firstClock
#print axioms LightDeflection.Receiver.spentTick
#print axioms LightDeflection.Receiver.nonnegativeTick
#print axioms LightDeflection.Receiver.farEnds
#print axioms LightDeflection.Receiver.bothEnd
#print axioms LightDeflection.Receiver.missingFar
#print axioms LightDeflection.Receiver.exactAdverse
#print axioms LightDeflection.Receiver.endMesh
#print axioms LightDeflection.Receiver.meshStop
#print axioms LightDeflection.Receiver.endNecessary
#print axioms LightDeflection.Receiver.clockAtLead
#print axioms LightDeflection.Receiver.leadLimit
#print axioms LightDeflection.Receiver.bondRemoval
#print axioms LightDeflection.Receiver.removeArea
#print axioms LightDeflection.Receiver.driveLower
#print axioms LightDeflection.Receiver.initialShare
#print axioms LightDeflection.Receiver.openingBound
#print axioms LightDeflection.Receiver.openingAdverse
#print axioms LightDeflection.Receiver.openingMesh
#print axioms LightDeflection.Receiver.channelSquares
#print axioms LightDeflection.Receiver.massZero
#print axioms LightDeflection.Receiver.splitSquares
#print axioms LightDeflection.Receiver.sidePositive
#print axioms LightDeflection.Receiver.planeFree
#print axioms LightDeflection.Receiver.areaPair
#print axioms LightDeflection.Receiver.planeNext
#print axioms LightDeflection.Receiver.splitReading
#print axioms LightDeflection.Receiver.wakeExact
#print axioms LightDeflection.Receiver.wakeLower
#print axioms LightDeflection.Receiver.baseIdentity
#print axioms LightDeflection.Receiver.forceProjection
#print axioms LightDeflection.Receiver.bestPossible
#print axioms LightDeflection.Receiver.pairWork
#print axioms LightDeflection.Receiver.combinedWork
#print axioms LightDeflection.Receiver.jointStep
#print axioms LightDeflection.Receiver.aheadQuiet
#print axioms LightDeflection.Receiver.emptyExit
#print axioms LightDeflection.Receiver.planeContact
#print axioms LightDeflection.Receiver.planeFirst
#print axioms LightDeflection.Receiver.planeLimit
#print axioms LightDeflection.Receiver.initialJoint
#print axioms LightDeflection.Receiver.rowStep
#print axioms LightDeflection.Receiver.outerBalance
#print axioms LightDeflection.Receiver.outerSigns
#print axioms LightDeflection.Receiver.motionNonneg
#print axioms LightDeflection.Receiver.jointNonneg
#print axioms LightDeflection.Receiver.linkFloor
#print axioms LightDeflection.Receiver.behindFront
#print axioms LightDeflection.Receiver.behindBalance
#print axioms LightDeflection.Receiver.storedPositive
#print axioms LightDeflection.Receiver.wakeOverTime
#print axioms LightDeflection.Receiver.linkSum
#print axioms LightDeflection.Receiver.linkEnvelope
#print axioms LightDeflection.Receiver.linkFades
#print axioms LightDeflection.Receiver.oscillatorWork
#print axioms LightDeflection.Receiver.release
#print axioms LightDeflection.Receiver.stillReserve
#print axioms LightDeflection.Receiver.trimWork
#print axioms LightDeflection.Receiver.twoFlows
#print axioms LightDeflection.Receiver.wakeMargin
#print axioms LightDeflection.Receiver.failureCost
#print axioms LightDeflection.Receiver.driveSquare
#print axioms LightDeflection.Receiver.driveTotal
#print axioms LightDeflection.Receiver.directBudget
#print axioms LightDeflection.Receiver.improvedMinimum
#print axioms LightDeflection.Receiver.springArea
#print axioms LightDeflection.Receiver.pairForm
#print axioms LightDeflection.Receiver.realPairBound
#print axioms LightDeflection.Receiver.pairLengthSq
#print axioms LightDeflection.Receiver.pairBound
#print axioms LightDeflection.Receiver.totalPairBound
#print axioms LightDeflection.Receiver.depthGreen
#print axioms LightDeflection.Receiver.swapPair
#print axioms LightDeflection.Receiver.actualWork
#print axioms LightDeflection.Receiver.siteWorkBound
#print axioms LightDeflection.Receiver.changeBound
#print axioms LightDeflection.Receiver.transQuiet
#print axioms LightDeflection.Receiver.mixQuiet
#print axioms LightDeflection.Receiver.quietPass
#print axioms LightDeflection.Receiver.initialSave
#print axioms LightDeflection.Receiver.siteSplit
#print axioms LightDeflection.Receiver.reducedRow
#print axioms LightDeflection.Receiver.rowForm
#print axioms LightDeflection.Receiver.sumIsWork
#print axioms LightDeflection.Receiver.grossBound
#print axioms LightDeflection.Receiver.parts
#print axioms LightDeflection.Receiver.driftBound
#print axioms LightDeflection.Receiver.workFormula
#print axioms LightDeflection.Receiver.netEnvelope
#print axioms LightDeflection.Receiver.capParts
#print axioms LightDeflection.Receiver.capOrder
#print axioms LightDeflection.Receiver.preciseGross
#print axioms LightDeflection.Receiver.preciseDrift
#print axioms LightDeflection.Receiver.workLimits
#print axioms LightDeflection.Receiver.separateLimits
#print axioms LightDeflection.Receiver.traceSplit
#print axioms LightDeflection.Receiver.lateCostNonneg
#print axioms LightDeflection.Receiver.costQuadratic
#print axioms LightDeflection.Receiver.traceSquare
#print axioms LightDeflection.Receiver.notYet
#print axioms LightDeflection.Receiver.delayChange
#print axioms LightDeflection.Receiver.firstDrift
#print axioms LightDeflection.Receiver.firstWork
#print axioms LightDeflection.Receiver.crossingRange
#print axioms LightDeflection.Receiver.smallerRange
#print axioms LightDeflection.Receiver.requiredDrift
#print axioms LightDeflection.Receiver.signsFromWork
#print axioms LightDeflection.Receiver.forcedBound
#print axioms LightDeflection.Receiver.intensityProduct
#print axioms LightDeflection.Receiver.laterGuarantee
#print axioms LightDeflection.Receiver.peelRow
#print axioms LightDeflection.Receiver.stationSplit
#print axioms LightDeflection.Receiver.stationSquare
#print axioms LightDeflection.Receiver.jointRemainder
#print axioms LightDeflection.Receiver.combineSquares
#print axioms LightDeflection.Receiver.coupledReading
#print axioms LightDeflection.Receiver.turnUnit
#print axioms LightDeflection.Receiver.turnGenuine
#print axioms LightDeflection.Receiver.phaseRatio
#print axioms LightDeflection.Receiver.phaseNorm
#print axioms LightDeflection.Receiver.phaseArea
#print axioms LightDeflection.Receiver.phaseLap
#print axioms LightDeflection.Receiver.actualMatter
#print axioms LightDeflection.Receiver.endpointStep
#print axioms LightDeflection.Receiver.rawFlux
#print axioms LightDeflection.Receiver.factorC
#print axioms LightDeflection.Receiver.factorP
#print axioms LightDeflection.Receiver.fifthChange
#print axioms LightDeflection.Receiver.localLoads
#print axioms LightDeflection.Receiver.phaseSwap
#print axioms LightDeflection.Receiver.phaseDot
#print axioms LightDeflection.Receiver.depart
#print axioms LightDeflection.Receiver.phaseStep
#print axioms LightDeflection.Receiver.productBound
#print axioms LightDeflection.Receiver.bothForces
#print axioms LightDeflection.Receiver.residualBound
#print axioms LightDeflection.Receiver.phaseQuiet
#print axioms LightDeflection.Receiver.phaseZero
#print axioms LightDeflection.Receiver.phaseReduced
#print axioms LightDeflection.Receiver.phaseFormula
#print axioms LightDeflection.Receiver.beforeRotation
#print axioms LightDeflection.Receiver.frontSlip
#print axioms LightDeflection.Receiver.slipTrack
#print axioms LightDeflection.Receiver.slipAbel
#print axioms LightDeflection.Receiver.matchedDrive
#print axioms LightDeflection.Receiver.axisDrives
#print axioms LightDeflection.Receiver.axialVariation
#print axioms LightDeflection.Receiver.launchOffset
#print axioms LightDeflection.Receiver.receiverSlip
#print axioms LightDeflection.Receiver.pairCapBound
#print axioms LightDeflection.Receiver.slipGrowth
#print axioms LightDeflection.Receiver.lateSlips
#print axioms LightDeflection.Receiver.costLimit
#print axioms LightDeflection.Receiver.cycleWindow
#print axioms LightDeflection.Receiver.phaseCorrection
#print axioms LightDeflection.Receiver.improvedWork
#print axioms LightDeflection.Receiver.improvedParts
#print axioms LightDeflection.Receiver.flowWindow
#print axioms LightDeflection.Receiver.forceSigns
#print axioms LightDeflection.Receiver.sharpenTrace
#print axioms LightDeflection.Receiver.noRigidArrival
#print axioms LightDeflection.Receiver.rigidStep
#print axioms LightDeflection.Receiver.signCredit
#print axioms LightDeflection.Receiver.exactReverse
#print axioms LightDeflection.Receiver.cycleProduct
#print axioms LightDeflection.Receiver.cycleGuarantee
#print axioms LightDeflection.Receiver.floorOrder
#print axioms LightDeflection.Receiver.bandTrack
#print axioms LightDeflection.Receiver.removeMatched
#print axioms LightDeflection.Receiver.bandSlip
#print axioms LightDeflection.Receiver.actualBand
#print axioms LightDeflection.Receiver.nativeAxes
#print axioms LightDeflection.Receiver.projectedLoads
#print axioms LightDeflection.Receiver.returnedSlip
#print axioms LightDeflection.Receiver.matchedReceiver
#print axioms LightDeflection.Receiver.matchedSize
#print axioms LightDeflection.Receiver.liveCancellation
#print axioms LightDeflection.Receiver.liveProjection
#print axioms LightDeflection.Receiver.nativeBand
#print axioms LightDeflection.Receiver.coefficientExact
#print axioms LightDeflection.Receiver.transverseRecurrence
#print axioms LightDeflection.Receiver.bandLength
#print axioms LightDeflection.Receiver.neededGrowth
#print axioms LightDeflection.Receiver.turnLaw
#print axioms LightDeflection.Receiver.turnSum
#print axioms LightDeflection.Receiver.turnStation
#print axioms LightDeflection.Receiver.springDepth
#print axioms LightDeflection.Receiver.turnGreen
#print axioms LightDeflection.Receiver.turnDivergence
#print axioms LightDeflection.Receiver.forceMatch
#print axioms LightDeflection.Receiver.sumMatch
#print axioms LightDeflection.Receiver.initialMatch
#print axioms LightDeflection.Receiver.springSeed
#print axioms LightDeflection.Receiver.seedOnly
#print axioms LightDeflection.Receiver.seedActive
#print axioms LightDeflection.Receiver.projectedPulse
#print axioms LightDeflection.Receiver.readRecurrence
#print axioms LightDeflection.Receiver.carryStep
#print axioms LightDeflection.Receiver.matchedLaunch
#print axioms LightDeflection.Receiver.lateMatch
#print axioms LightDeflection.Receiver.passedFront
#print axioms LightDeflection.Receiver.splitPulse
#print axioms LightDeflection.Receiver.readPower
#print axioms LightDeflection.Receiver.readFlux
#print axioms LightDeflection.Receiver.matchedEnvelope
#print axioms LightDeflection.Receiver.matchedFades
#print axioms LightDeflection.Receiver.forceTrace
#print axioms LightDeflection.Receiver.signedWork
#print axioms LightDeflection.Receiver.exactDirection
#print axioms LightDeflection.Receiver.matchedKicks
#print axioms LightDeflection.Receiver.stepSize
#print axioms LightDeflection.Receiver.scoreRange
#print axioms LightDeflection.Receiver.enoughDirection
#print axioms LightDeflection.Receiver.matchedTrace
#print axioms LightDeflection.Receiver.matchedMinimum
#print axioms LightDeflection.Receiver.certifiedKicks
#print axioms LightDeflection.Receiver.certifiedFraction
#print axioms LightDeflection.Receiver.sustainedFromSpring
#print axioms LightDeflection.Receiver.paidStep
#print axioms LightDeflection.Receiver.motionPos
#print axioms LightDeflection.Receiver.stillPair
#print axioms LightDeflection.Receiver.frontRest
#print axioms LightDeflection.Receiver.firstSmall
#print axioms LightDeflection.Receiver.pairNormSum
#print axioms LightDeflection.Receiver.stillMotion
#print axioms LightDeflection.Receiver.payPrefix
#print axioms LightDeflection.Receiver.stationBalance
#print axioms LightDeflection.Receiver.firstMotion
#print axioms LightDeflection.Receiver.firstPositive
#print axioms LightDeflection.Receiver.payLink
#print axioms LightDeflection.Receiver.incomingSplit
#print axioms LightDeflection.Receiver.noFarContact
#print axioms LightDeflection.Receiver.signedInterval
#print axioms LightDeflection.Receiver.tailLoss
#print axioms LightDeflection.Receiver.vanishingLoss
#print axioms LightDeflection.Receiver.regionBalance
#print axioms LightDeflection.Receiver.frontRetained
#print axioms LightDeflection.Receiver.regionStrict
#print axioms LightDeflection.Receiver.grossTest
#print axioms LightDeflection.Receiver.arrivalWork
#print axioms LightDeflection.Receiver.paidFirst
#print axioms LightDeflection.Receiver.oneLayer
#print axioms LightDeflection.Receiver.tailRegion
#print axioms LightDeflection.Receiver.uniformLoss
#print axioms LightDeflection.Receiver.noFixedDeficit
#print axioms LightDeflection.Receiver.workAcross
#print axioms LightDeflection.Receiver.workDirect
#print axioms LightDeflection.Receiver.workTests
#print axioms LightDeflection.Receiver.takebackHelps
#print axioms LightDeflection.Receiver.pairedReading
#print axioms LightDeflection.Receiver.lateSplit
#print axioms LightDeflection.Receiver.motionReading
#print axioms LightDeflection.Receiver.sameDepthEnergy
#print axioms LightDeflection.Receiver.exteriorRatio
#print axioms LightDeflection.Receiver.springLower
#print axioms LightDeflection.Receiver.floorThrough
#print axioms LightDeflection.Receiver.lowerDirection
#print axioms LightDeflection.Receiver.adverseSupply
#print axioms LightDeflection.Receiver.supplyRatio
#print axioms LightDeflection.Receiver.lateMarginBound
#print axioms LightDeflection.Receiver.enoughBoth
#print axioms LightDeflection.Receiver.pulseInterference
#print axioms LightDeflection.Receiver.narrowOverlap
#print axioms LightDeflection.Receiver.necessaryCancellation
#print axioms LightDeflection.Receiver.oneChange
#print axioms LightDeflection.Receiver.changeTotal
#print axioms LightDeflection.Receiver.totalAllowance
#print axioms LightDeflection.Receiver.changeBudget
#print axioms LightDeflection.Receiver.mismatchesSuffice
#print axioms LightDeflection.Receiver.ifLateSilent
#print axioms LightDeflection.Receiver.movingPower
#print axioms LightDeflection.Receiver.frontBudget
#print axioms LightDeflection.Receiver.contactOnly
#print axioms LightDeflection.Receiver.allowanceSum
#print axioms LightDeflection.Receiver.edgeCeiling
#print axioms LightDeflection.Receiver.edgeVanishes
#print axioms LightDeflection.Receiver.noPrefixFloor
#print axioms LightDeflection.Receiver.frontSpring
#print axioms LightDeflection.Receiver.twoSides
#print axioms LightDeflection.Receiver.exchangeCeiling
#print axioms LightDeflection.Receiver.exchangeVanishes
#print axioms LightDeflection.Receiver.swingLimit
#print axioms LightDeflection.Receiver.swingTotal
#print axioms LightDeflection.Receiver.pushBound
#print axioms LightDeflection.Receiver.meanExact
#print axioms LightDeflection.Receiver.observedBound
#print axioms LightDeflection.Receiver.meanBounds
#print axioms LightDeflection.Receiver.shareLimit
#print axioms LightDeflection.Receiver.sharePass
#print axioms LightDeflection.Receiver.shareBound
#print axioms LightDeflection.Receiver.shareSurvival
#print axioms LightDeflection.Receiver.speedSq
#print axioms LightDeflection.Receiver.speedStep
#print axioms LightDeflection.Receiver.speedEnergy
#print axioms LightDeflection.Receiver.freeStepError
#print axioms LightDeflection.Receiver.extraBound
#print axioms LightDeflection.Receiver.extraEnergy
#print axioms LightDeflection.Receiver.extraCount
#print axioms LightDeflection.Receiver.excessKicks
#print axioms LightDeflection.Receiver.excessSignal
#print axioms LightDeflection.Receiver.excessAndFlow
#print axioms LightDeflection.Receiver.weightedWork
#print axioms LightDeflection.Receiver.meanRemainder
#print axioms LightDeflection.Receiver.meanDifference
#print axioms LightDeflection.Receiver.laterIff
#print axioms LightDeflection.EmptyFar.kernelPositive
#print axioms LightDeflection.EmptyFar.rowLaw
#print axioms LightDeflection.EmptyFar.outerMatter
#print axioms LightDeflection.EmptyFar.emptyControl
#print axioms LightDeflection.EmptyFar.smallProfile
#print axioms LightDeflection.EmptyFar.exactMotion
#print axioms LightDeflection.EmptyFar.readings
#print axioms LightDeflection.EmptyFar.farData
#print axioms LightDeflection.EmptyFar.storedSlope
#print axioms LightDeflection.EmptyFar.pointEnergy
#print axioms LightDeflection.EmptyFar.factorRoot
#print axioms LightDeflection.EmptyFar.upperAt
#print axioms LightDeflection.EmptyFar.upperSlope
#print axioms LightDeflection.EmptyFar.lowerSlope
#print axioms LightDeflection.EmptyFar.deficitBounds
#print axioms LightDeflection.EmptyFar.exactRoots
#print axioms LightDeflection.EmptyFar.zeroValid
#print axioms LightDeflection.EmptyFar.deficitSlope
#print axioms LightDeflection.EmptyFar.rootSlope
#print axioms LightDeflection.EmptyFar.localResponse
#print axioms LightDeflection.EmptyFar.rootSmooth
#print axioms LightDeflection.EmptyFar.seedRegular
#print axioms LightDeflection.EmptyFar.probeFree
#print axioms LightDeflection.EmptyFar.seedZero
#print axioms LightDeflection.EmptyFar.controlWave
#print axioms LightDeflection.EmptyFar.tailRegular
#print axioms LightDeflection.EmptyFar.seedAgreement
#print axioms LightDeflection.EmptyFar.coneAgreement
#print axioms LightDeflection.EmptyFar.pairFlat
#print axioms LightDeflection.EmptyFar.flatDrive
#print axioms LightDeflection.EmptyFar.transverseFlat
#print axioms LightDeflection.EmptyFar.exteriorWave
#print axioms LightDeflection.EmptyFar.flatPair
#print axioms LightDeflection.EmptyFar.flowFlat
#print axioms LightDeflection.EmptyFar.energyFlat
#print axioms LightDeflection.EmptyFar.finiteFree
#print axioms LightDeflection.EmptyFar.undisturbed
#print axioms LightDeflection.EmptyFar.patchAgreement
#print axioms LightDeflection.EmptyFar.patchControl
#print axioms LightDeflection.EmptyFar.patchFlow
#print axioms LightDeflection.EmptyFar.earlier
#print axioms LightDeflection.EmptyFar.windowFlat
#print axioms LightDeflection.EmptyFar.controlAndResponse
#print axioms LightDeflection.EmptyFar.scaleDensity
#print axioms LightDeflection.EmptyFar.scaleArea
#print axioms LightDeflection.EmptyFar.scaleAdj
#print axioms LightDeflection.EmptyFar.scaledStep
#print axioms LightDeflection.EmptyFar.factorLoad
#print axioms LightDeflection.EmptyFar.centralLoad
#print axioms LightDeflection.EmptyFar.rootRegular
#print axioms LightDeflection.EmptyFar.psiRegular
#print axioms LightDeflection.EmptyFar.restoreSeed
#print axioms LightDeflection.EmptyFar.initialMatch
#print axioms LightDeflection.EmptyFar.restoreRun
#print axioms LightDeflection.EmptyFar.beginRegular
#print axioms LightDeflection.EmptyFar.stepRegular
#print axioms LightDeflection.EmptyFar.allRegular
#print axioms LightDeflection.EmptyFar.rateLaw
#print axioms LightDeflection.EmptyFar.driveLaw
#print axioms LightDeflection.EmptyFar.slopeLaw
#print axioms LightDeflection.EmptyFar.matterCone
#print axioms LightDeflection.EmptyFar.localLaw
#print axioms LightDeflection.EmptyFar.noLocalGain
#print axioms LightDeflection.EmptyFar.darkOutside
#print axioms LightDeflection.EmptyFar.noLostFlow
#print axioms LightDeflection.EmptyFar.everyBond
#print axioms LightDeflection.EmptyFar.smoothLayer
#print axioms LightDeflection.EmptyFar.actualLayer
#print axioms LightDeflection.EmptyFar.signedRecord
#print axioms LightDeflection.EmptyFar.bearingSlope
#print axioms LightDeflection.EmptyFar.netSlope
#print axioms LightDeflection.EmptyFar.fixedProfile
#print axioms LightDeflection.EmptyFar.mirrorPulse
#print axioms LightDeflection.EmptyFar.mirrorBand
#print axioms LightDeflection.EmptyFar.lateralZero
#print axioms LightDeflection.EmptyFar.cleanControl
#print axioms LightDeflection.EmptyFar.reducedRate
#print axioms LightDeflection.EmptyFar.centeredNull
#print axioms LightDeflection.EmptyFar.accumulated
#print axioms LightDeflection.EmptyFar.passageLimit
#print axioms LightDeflection.EmptyFar.inwardTest
#print axioms LightDeflection.Joint.localChange
#print axioms LightDeflection.Joint.probeStep
#print axioms LightDeflection.Joint.accumulatedBody
#print axioms LightDeflection.Joint.splitLink
#print axioms LightDeflection.Joint.collapsed
#print axioms LightDeflection.Joint.acrossEq
#print axioms LightDeflection.Joint.planeEq
#print axioms LightDeflection.Joint.phaseSpring
#print axioms LightDeflection.Joint.temporalPhase
#print axioms LightDeflection.Joint.phaseOnly
#print axioms LightDeflection.Joint.matchMean
#print axioms LightDeflection.Joint.bodySlope
#print axioms LightDeflection.Joint.centerZero
#print axioms LightDeflection.Joint.centerSlope
#print axioms LightDeflection.Joint.directionSlope
#print axioms LightDeflection.Joint.lightSlope
#print axioms LightDeflection.Joint.frequencyIndependent
#print axioms LightDeflection.Joint.trialFree
#print axioms LightDeflection.Joint.trialStep
#print axioms LightDeflection.Joint.phaseInsufficient
#print axioms LightDeflection.Joint.staysDark
#print axioms LightDeflection.Joint.needsCorrection
#print axioms LightDeflection.Joint.signalSlopes
#print axioms LightDeflection.Joint.slopeQuotient
#print axioms LightDeflection.Joint.directRatio
#print axioms LightDeflection.Joint.jointSlope
#print axioms LightDeflection.Joint.reducedComparison
#print axioms LightDeflection.Joint.ratioLimit
#print axioms LightDeflection.Receiver.repDepth
#print axioms LightDeflection.Receiver.accounting
#print axioms LightDeflection.Receiver.stackLaw
#print axioms LightDeflection.Receiver.toneUnit
#print axioms LightDeflection.Receiver.toneDiff
#print axioms LightDeflection.Receiver.costZero
#print axioms LightDeflection.Receiver.costFlat
#print axioms LightDeflection.Receiver.costFade
#print axioms LightDeflection.Receiver.tonePair
#print axioms LightDeflection.Receiver.upstream
#print axioms LightDeflection.Receiver.startValue
#print axioms LightDeflection.Receiver.startLink
#print axioms LightDeflection.Receiver.startStore
#print axioms LightDeflection.Receiver.incomingTone
#print axioms LightDeflection.Receiver.cleanPair
#print axioms LightDeflection.Receiver.cleanEntry
#print axioms LightDeflection.Receiver.costEven
#print axioms LightDeflection.Receiver.uniformStart
#print axioms LightDeflection.Receiver.occupiedEdge
#print axioms LightDeflection.Receiver.incidentEdge
#print axioms LightDeflection.Receiver.darkStart
#print axioms LightDeflection.Receiver.stackJoin
#print axioms LightDeflection.Receiver.startSum
#print axioms LightDeflection.Receiver.exactBudget
#print axioms LightDeflection.Receiver.storedFade
#print axioms LightDeflection.Receiver.forwardFade
#print axioms LightDeflection.Receiver.unitFade
#print axioms LightDeflection.Receiver.upstreamFade
#print axioms LightDeflection.Receiver.unscale
#print axioms LightDeflection.Receiver.availableLimit
#print axioms LightDeflection.Receiver.protectedLinks
#print axioms LightDeflection.Receiver.cutMatch
#print axioms LightDeflection.Receiver.meterBudget
#print axioms LightDeflection.Receiver.stationPass
#print axioms LightDeflection.Receiver.scaledBudget
#print axioms LightDeflection.Receiver.supplyNeeded
#print axioms LightDeflection.Receiver.bothStations
#print axioms LightDeflection.Receiver.initialTransverse
#print axioms LightDeflection.Receiver.earnedEq
#print axioms LightDeflection.Receiver.combinedBudget
#print axioms LightDeflection.Receiver.wholePositive
#print axioms LightDeflection.Receiver.withdrawalLimit
#print axioms LightDeflection.Marker.forwardSample
#print axioms LightDeflection.Marker.sampleFree
#print axioms LightDeflection.Marker.signalAt
#print axioms LightDeflection.Marker.initialAmp
#print axioms LightDeflection.Marker.distanceFlip
#print axioms LightDeflection.Marker.swapNorm
#print axioms LightDeflection.Marker.equalStart
#print axioms LightDeflection.Marker.commonLayers
#print axioms LightDeflection.Marker.firstBlind
#print axioms LightDeflection.Marker.harmonicFlux
#print axioms LightDeflection.Marker.scalePositive
#print axioms LightDeflection.Marker.fluxScale
#print axioms LightDeflection.Marker.inputLimit
#print axioms LightDeflection.Marker.nonzeroInput
#print axioms LightDeflection.Marker.initialReverse
#print axioms LightDeflection.Marker.firstTransfer
#print axioms LightDeflection.Marker.firstPower
#print axioms LightDeflection.Marker.directionSeen
#print axioms LightDeflection.Marker.centered
#print axioms LightDeflection.Marker.separate
#print axioms LightDeflection.Marker.toneProduct
#print axioms LightDeflection.Marker.spinPower
#print axioms LightDeflection.Marker.tuned
#print axioms LightDeflection.Marker.spinUnit
#print axioms LightDeflection.Marker.calibration
#print axioms LightDeflection.Marker.demodPower
#print axioms LightDeflection.Marker.reading
#print axioms LightDeflection.Marker.lower
#print axioms LightDeflection.Marker.shareBounds
#print axioms LightDeflection.Marker.lateOnly
#print axioms LightDeflection.Marker.sufficient
#print axioms LightDeflection.Marker.driveEq
#print axioms LightDeflection.Marker.dark
#print axioms LightDeflection.Marker.integrate
#print axioms LightDeflection.Marker.responseLaw
#print axioms LightDeflection.Marker.baselinePos
#print axioms LightDeflection.Marker.spinChord
#print axioms LightDeflection.Marker.factorLimit
#print axioms LightDeflection.Marker.stableScale
#print axioms LightDeflection.Marker.survivalTest
#print axioms LightDeflection.Marker.contrastTest
#print axioms LightDeflection.Marker.referenceAt
#print axioms LightDeflection.Marker.distinctReference
#print axioms LightDeflection.Marker.detectorLaw
#print axioms LightDeflection.Marker.measuredLimit
#print axioms LightDeflection.Marker.netSplit
#print axioms LightDeflection.Marker.transferLimit
#print axioms LightDeflection.Marker.directionalPass
#print axioms LightDeflection.Marker.firstScale
#print axioms LightDeflection.Marker.stationTest
#print axioms LightDeflection.Marker.endFromTrack
#print axioms LightDeflection.Marker.onlyForces
#print axioms LightDeflection.Marker.paired
#print axioms LightDeflection.Marker.zeroPrefix
#print axioms LightDeflection.Marker.weightLaw
#print axioms LightDeflection.Marker.lateForce
#print axioms LightDeflection.Marker.calibrated
#print axioms LightDeflection.Marker.coefficientBound
#print axioms LightDeflection.Marker.lateBound
#print axioms LightDeflection.Marker.noGain
#print axioms LightDeflection.Marker.untouched
#print axioms LightDeflection.Marker.axialUpdate
#print axioms LightDeflection.Marker.lapLimit
#print axioms LightDeflection.Marker.seedBound
#print axioms LightDeflection.Marker.rimRadius
#print axioms LightDeflection.Marker.diagonal
#print axioms LightDeflection.Marker.axialMatch
#print axioms LightDeflection.Marker.wedgeLaw
#print axioms LightDeflection.Marker.twoSided
#print axioms LightDeflection.Marker.edgeBounds
#print axioms LightDeflection.Marker.backOdd
#print axioms LightDeflection.Marker.gapBounds
#print axioms LightDeflection.Marker.clamp
#print axioms LightDeflection.Marker.seedValue
#print axioms LightDeflection.Marker.scaledSeed
#print axioms LightDeflection.Marker.atCut
#print axioms LightDeflection.Marker.fading
#print axioms LightDeflection.Marker.nextTurn
#print axioms LightDeflection.Marker.chiLeads
#print axioms LightDeflection.Marker.chiSeen
#print axioms LightDeflection.Interference.rotorGap
#print axioms LightDeflection.Interference.timesUnit
#print axioms LightDeflection.Interference.bathDisk
#print axioms LightDeflection.Interference.popFloor
#print axioms LightDeflection.Interference.halfBound
#print axioms LightDeflection.Interference.positiveStep
#print axioms LightDeflection.Interference.pointDepth
#print axioms LightDeflection.Interference.rotateP
#print axioms LightDeflection.Interference.rotateC
#print axioms LightDeflection.Interference.massNorm
#print axioms LightDeflection.Interference.clockClose
#print axioms LightDeflection.Interference.rotationDisk
#print axioms LightDeflection.Interference.withinGuard
#print axioms LightDeflection.Interference.flatStep
#print axioms LightDeflection.Interference.sameColumn
#print axioms LightDeflection.Interference.siteDepth
#print axioms LightDeflection.Interference.siteGuard
#print axioms LightDeflection.Interference.pointGuard
#print axioms LightDeflection.Interference.stationAxes
#print axioms LightDeflection.Interference.returnIdentity
#print axioms LightDeflection.Interference.alongStep
#print axioms LightDeflection.Interference.coupledStep
#print axioms LightDeflection.Interference.reinforces
#print axioms LightDeflection.Interference.jointPower
#print axioms LightDeflection.Interference.commonDrive
#print axioms LightDeflection.Interference.stencil
#print axioms LightDeflection.Interference.stationStart
#print axioms LightDeflection.Interference.driveSplit
#print axioms LightDeflection.Interference.decomposition
#print axioms LightDeflection.Interference.addPower
#print axioms LightDeflection.Interference.timePower
#print axioms LightDeflection.Interference.scoreEq
#print axioms LightDeflection.Interference.forwardScore
#print axioms LightDeflection.Interference.differenceScore
#print axioms LightDeflection.Interference.transmission
#print axioms LightDeflection.Interference.separateFront
#print axioms LightDeflection.Interference.frontSmall
#print axioms LightDeflection.Interference.frontVanish
#print axioms LightDeflection.Interference.remainderError
#print axioms LightDeflection.Interference.gainCriterion
#print axioms LightDeflection.Interference.stationDiff
#print axioms LightDeflection.Interference.farSplit
#print axioms LightDeflection.Interference.stationRecurrence
#print axioms LightDeflection.Interference.startNorm
#print axioms LightDeflection.Interference.launchBound
#print axioms LightDeflection.Interference.carryError
#print axioms LightDeflection.Interference.reductionBound
#print axioms LightDeflection.Interference.reductionLimit
#print axioms LightDeflection.Interference.contrastSurvival
#print axioms LightDeflection.Receiver.flowSign
#print axioms LightDeflection.Receiver.drivePositive
#print axioms LightDeflection.Receiver.squareLoss
#print axioms LightDeflection.Receiver.bestReading
#print axioms LightDeflection.Receiver.oneReceiver
#print axioms LightDeflection.Receiver.forwardPassage
#print axioms LightDeflection.Joint.stripWork
#print axioms LightDeflection.Joint.stripBalance
#print axioms LightDeflection.Joint.stripCentered
#print axioms LightDeflection.Joint.widthPos
#print axioms LightDeflection.Joint.stripSlope
#print axioms LightDeflection.Joint.stripReadSlope
#print axioms LightDeflection.Joint.bodyReadSlope
#print axioms LightDeflection.Joint.bodyReadExact
#print axioms LightDeflection.Joint.pairedSlope
#print axioms LightDeflection.Joint.pairedZero
#print axioms LightDeflection.Joint.nativeResponse
#print axioms LightDeflection.Joint.slopeBound
#print axioms LightDeflection.Joint.fromStrips
#print axioms LightDeflection.Joint.calibrationRequired
#print axioms LightDeflection.Receiver.costTest
#print axioms LightDeflection.Receiver.costBound
#print axioms LightDeflection.Receiver.launchPassage
#print axioms LightDeflection.Receiver.sharedStore
#print axioms LightDeflection.Receiver.motionBound
#print axioms LightDeflection.Receiver.motionFloor
#print axioms LightDeflection.Receiver.bothCosts
#print axioms LightDeflection.Receiver.uniformGap
#print axioms LightDeflection.Receiver.kineticPassage
#print axioms LightDeflection.Receiver.frontFades
#print axioms LightDeflection.Receiver.driveStart
#print axioms LightDeflection.Ranging.ratePos
#print axioms LightDeflection.Ranging.backgroundClock
#print axioms LightDeflection.Ranging.uniformWatch
#print axioms LightDeflection.Ranging.agreeBefore
#print axioms LightDeflection.Ranging.rangeIdentity
#print axioms LightDeflection.Ranging.rangePositive
#print axioms LightDeflection.Ranging.diagonal
#print axioms LightDeflection.Ranging.readAcceleration
#print axioms LightDeflection.Ranging.uniqueScale
#print axioms LightDeflection.Ranging.meanConversion
#print axioms LightDeflection.Ranging.calibratedSlope
#print axioms LightDeflection.Ranging.reducedMass
#print axioms LightDeflection.Ranging.fourTest
#print axioms LightDeflection.Ranging.linkTwice
#print axioms LightDeflection.Ranging.axisTwice
#print axioms LightDeflection.Ranging.reflectNeighbor
#print axioms LightDeflection.Ranging.reflectLap
#print axioms LightDeflection.Ranging.fixedControl
#print axioms LightDeflection.Ranging.lateralFree
#print axioms LightDeflection.Ranging.sameStamp
#print axioms LightDeflection.Ranging.sameRange
#print axioms LightDeflection.Ranging.alignSample
#print axioms LightDeflection.Ranging.timeRatio
#print axioms LightDeflection.Ranging.stableScale
#print axioms LightDeflection.Ranging.staticReading
#print axioms LightDeflection.Receiver.areaLinksPos
#print axioms LightDeflection.Receiver.areaSquares
#print axioms LightDeflection.Receiver.chiSquare
#print axioms LightDeflection.Receiver.psiSquare
#print axioms LightDeflection.Receiver.turnFloor
#print axioms LightDeflection.Receiver.weightFloor
#print axioms LightDeflection.Receiver.ambientFloor
#print axioms LightDeflection.Receiver.liveCap
#print axioms LightDeflection.Receiver.withinBand
#print axioms LightDeflection.Receiver.mixedBound
#print axioms LightDeflection.Receiver.advanceExpansion
#print axioms LightDeflection.Receiver.weightBound
#print axioms LightDeflection.Receiver.rowStored
#print axioms LightDeflection.Receiver.powerPos
#print axioms LightDeflection.Receiver.referenceMinimum
#print axioms LightDeflection.Receiver.debtBound
#print axioms LightDeflection.Receiver.terminalBound
#print axioms LightDeflection.Receiver.surplusLower
#print axioms LightDeflection.Receiver.referenceCredit
#print axioms LightDeflection.Receiver.integratedCredit
#print axioms LightDeflection.Receiver.bothReceivers
#print axioms LightDeflection.Receiver.storagePassage
#print axioms LightDeflection.Receiver.selfValue
#print axioms LightDeflection.Receiver.rotateStep
#print axioms LightDeflection.Receiver.rotatedLoad
#print axioms LightDeflection.Receiver.returnedStep
#print axioms LightDeflection.Receiver.returnedSum
#print axioms LightDeflection.Receiver.nextSharePos
#print axioms LightDeflection.Receiver.freeFloor
#print axioms LightDeflection.Receiver.freeRow
#print axioms LightDeflection.Receiver.freeTerminal
#print axioms LightDeflection.Receiver.freeReceivers
#print axioms LightDeflection.Receiver.noDebt
#print axioms LightDeflection.Receiver.freePower
#print axioms LightDeflection.Receiver.freePassage
#print axioms LightDeflection.Receiver.driveScale
#print axioms LightDeflection.Receiver.costMargin
#print axioms LightDeflection.Receiver.calibratedFloor
#print axioms LightDeflection.Receiver.jointTest
#print axioms LightDeflection.Receiver.uniformTest
#print axioms LightDeflection.Receiver.necessaryScale
#print axioms LightDeflection.Receiver.scaleAtBoth
#print axioms LightDeflection.Receiver.fromZeroCost
#print axioms LightDeflection.Receiver.boundedCriterion
#print axioms LightDeflection.Joint.projectSub
#print axioms LightDeflection.Joint.projectScale
#print axioms LightDeflection.Joint.projectDiv
#print axioms LightDeflection.Joint.projectFlip
#print axioms LightDeflection.Joint.removeEven
#print axioms LightDeflection.Joint.sevenExact
#print axioms LightDeflection.Joint.sameSeed
#print axioms LightDeflection.Joint.sameEnergy
#print axioms LightDeflection.Joint.stripSplit
#print axioms LightDeflection.Joint.lightSplit
#print axioms LightDeflection.Joint.centerCorrection
#print axioms LightDeflection.Joint.areaFormula
#print axioms LightDeflection.Joint.driftRow
#print axioms LightDeflection.Joint.motionRowExact
#print axioms LightDeflection.Joint.endpointRow
#print axioms LightDeflection.Joint.correctedExact
#print axioms LightDeflection.Joint.jointProjection
#print axioms LightDeflection.Joint.jointExpansion
#print axioms LightDeflection.Joint.nativeCombined
#print axioms LightDeflection.Joint.discardSymmetric
#print axioms LightDeflection.Joint.areaPhaseExact
#print axioms LightDeflection.Joint.phaseCoefficient
#print axioms LightDeflection.Joint.beamChange
#print axioms LightDeflection.Joint.beamExact
#print axioms LightDeflection.Joint.channelCoefficient
#print axioms LightDeflection.Joint.signedBound
#print axioms LightDeflection.Joint.ratioError
#print axioms LightDeflection.Release.amountLaw
#print axioms LightDeflection.Release.amountSmooth
#print axioms LightDeflection.Release.centerScale
#print axioms LightDeflection.Release.meanLaw
#print axioms LightDeflection.Release.releaseSlope
#print axioms LightDeflection.Release.responsePos
#print axioms LightDeflection.Release.changeSmooth
#print axioms LightDeflection.Release.rateLaw
#print axioms LightDeflection.Release.radiusLaw
#print axioms LightDeflection.Release.outwardRadial
#print axioms LightDeflection.Release.radialSize
#print axioms LightDeflection.Release.radialFar
#print axioms LightDeflection.Release.bandLaw
#print axioms LightDeflection.Release.bandLimit
#print axioms LightDeflection.Release.bandPositive
#print axioms LightDeflection.Release.alignedTrial
#print axioms LightDeflection.Release.massLaw
#print axioms LightDeflection.Release.massPositive
#print axioms LightDeflection.Release.twiceAmplitude
#print axioms LightDeflection.Release.separate
#print axioms LightDeflection.Release.obstruction
#print axioms LightDeflection.Release.adjacentFade
#print axioms LightDeflection.Release.factorLaw
#print axioms LightDeflection.Release.radiusLimit
#print axioms LightDeflection.Release.releaseFades
#print axioms LightDeflection.Release.integralLaw
#print axioms LightDeflection.Release.scalePositive
#print axioms LightDeflection.Release.scaleLimit
#print axioms LightDeflection.Release.scaleTwice
#print axioms LightDeflection.Release.pushNormalized
#print axioms LightDeflection.Release.onlyDiagonal
#print axioms LightDeflection.Release.sixVanish
#print axioms LightDeflection.Release.diagonalSlope
#print axioms LightDeflection.Release.weighted
#print axioms LightDeflection.Passage.initialRegular
#print axioms LightDeflection.Passage.allRegular
#print axioms LightDeflection.Passage.endsLaw
#print axioms LightDeflection.Passage.smoothRule
#print axioms LightDeflection.Passage.bodyData
#print axioms LightDeflection.Passage.recordData
#print axioms LightDeflection.Passage.window
#print axioms LightDeflection.Passage.afterFirst
#print axioms LightDeflection.Passage.firstFades
#print axioms LightDeflection.Passage.crossingSmooth
#print axioms LightDeflection.Passage.netStep
#print axioms LightDeflection.Passage.netSum
#print axioms LightDeflection.Passage.exactReading
#print axioms LightDeflection.Passage.edgeMoment
#print axioms LightDeflection.Passage.edgeKick
#print axioms LightDeflection.Passage.residual
#print axioms LightDeflection.Passage.lateShiftLaw
#print axioms LightDeflection.Passage.limitReading
#print axioms LightDeflection.Passage.units
#print axioms LightDeflection.Passage.opticalLaw
#print axioms LightDeflection.Passage.matterLaw
#print axioms LightDeflection.Passage.fullRule
#print axioms LightDeflection.Passage.kickLaw
#print axioms LightDeflection.Passage.sumKicks
#print axioms LightDeflection.Passage.impulseLaw
#print axioms LightDeflection.Passage.calibration
#print axioms LightDeflection.Passage.boundedImpulse
#print axioms LightDeflection.Passage.coefficient
#print axioms LightDeflection.PushBalance.gainAlgebra
#print axioms LightDeflection.PushBalance.gainSlope
#print axioms LightDeflection.PushBalance.first
#print axioms LightDeflection.PushBalance.evenPositive
#print axioms LightDeflection.PushBalance.dragPos
#print axioms LightDeflection.PushBalance.biasLimit
#print axioms LightDeflection.PushBalance.firstLimit
#print axioms LightDeflection.PushBalance.opposite
#print axioms LightDeflection.PushBalance.radius
#print axioms LightDeflection.PushBalance.accumulated
#print axioms LightDeflection.PushBalance.frontLimit
#print axioms LightDeflection.PushBalance.nextRadius
#print axioms LightDeflection.PushBalance.handoff
#print axioms LightDeflection.PushBalance.timedLaw
#print axioms LightDeflection.PushBalance.pairedWindows
#print axioms LightDeflection.PushBalance.pairedReadout
#print axioms LightDeflection.PushBalance.negativeKick
#print axioms LightDeflection.PushBalance.gap
#print axioms LightDeflection.PushBalance.incompatible
#print axioms LightDeflection.PushBalance.realize
#print axioms LightDeflection.PushBalance.laterFloor
#print axioms LightDeflection.PushBalance.slowLimit
#print axioms LightDeflection.PushBalance.pairedFront
#print axioms LightDeflection.PushBalance.evenWindow
#print axioms LightDeflection.PushBalance.requiredOdd
#print axioms LightDeflection.Transport.diagonalFactor
#print axioms LightDeflection.Transport.linkPrice
#print axioms LightDeflection.Transport.weightPos
#print axioms LightDeflection.Transport.sumPos
#print axioms LightDeflection.Transport.liftPrice
#print axioms LightDeflection.Transport.powerExact
#print axioms LightDeflection.Transport.netPrice
#print axioms LightDeflection.Transport.floorJump
#print axioms LightDeflection.Transport.restoring
#print axioms LightDeflection.Transport.identity
#print axioms LightDeflection.Transport.exposurePrice
#print axioms LightDeflection.Transport.fieldBound
#print axioms LightDeflection.Transport.necessary
#print axioms LightDeflection.Transport.requiredLoad
#print axioms LightDeflection.Transport.noSmoothPassage
#print axioms LightDeflection.Transport.incident
#print axioms LightDeflection.Transport.copyDrive
#print axioms LightDeflection.Transport.copyBonds
#print axioms LightDeflection.Transport.patchCopies
#print axioms LightDeflection.Transport.clockGap
#print axioms LightDeflection.Transport.incidentLoad
#print axioms LightDeflection.Transport.requiredBonds
#print axioms LightDeflection.Transport.constantModulus
#print axioms LightDeflection.Transport.cleanFlux
#print axioms LightDeflection.Transport.traceFlux
#print axioms LightDeflection.Transport.incidentTest
#print axioms LightDeflection.Mobility.realIn
#print axioms LightDeflection.Mobility.takeReal
#print axioms LightDeflection.Mobility.takeImag
#print axioms LightDeflection.Mobility.conjugate
#print axioms LightDeflection.Mobility.orbitJoint
#print axioms LightDeflection.Mobility.areaJoint
#print axioms LightDeflection.Mobility.adjJoint
#print axioms LightDeflection.Mobility.lapJoint
#print axioms LightDeflection.Mobility.densityJoint
#print axioms LightDeflection.Mobility.nextJoint
#print axioms LightDeflection.Mobility.populationJoint
#print axioms LightDeflection.Mobility.pitchJoint
#print axioms LightDeflection.Mobility.priorJoint
#print axioms LightDeflection.Mobility.propagation
#print axioms LightDeflection.Mobility.mixed
#print axioms LightDeflection.Mobility.valueJoint
#print axioms LightDeflection.Mobility.noArea
#print axioms LightDeflection.Mobility.noCurrent
#print axioms LightDeflection.Mobility.transverse
#print axioms LightDeflection.Mobility.sumZero
#print axioms LightDeflection.Mobility.noLinear
#print axioms LightDeflection.Mobility.matched
#print axioms LightDeflection.Mobility.trackEq
#print axioms LightDeflection.Mobility.trackZero
#print axioms LightDeflection.Mobility.trackFlat
#print axioms LightDeflection.Mobility.rateZero
#print axioms LightDeflection.Mobility.rateFlat
#print axioms LightDeflection.Mobility.rangeStep
#print axioms LightDeflection.Mobility.rangeZero
#print axioms LightDeflection.Mobility.rangeFlat
#print axioms LightDeflection.Mobility.flatCalibration
#print axioms LightDeflection.Mobility.smallMoving
#print axioms LightDeflection.Mobility.matchedSmall
#print axioms LightDeflection.Mobility.alternatives
#print axioms LightDeflection.Mobility.varying
#print axioms LightDeflection.Mobility.residualLimit
#print axioms LightDeflection.Stability.pairNorm
#print axioms LightDeflection.Stability.areaBound
#print axioms LightDeflection.Stability.lapBound
#print axioms LightDeflection.Stability.adjBound
#print axioms LightDeflection.Stability.densityBox
#print axioms LightDeflection.Stability.densityFloor
#print axioms LightDeflection.Stability.psiStep
#print axioms LightDeflection.Stability.chiStep
#print axioms LightDeflection.Stability.steep
#print axioms LightDeflection.Stability.envelopeLarge
#print axioms LightDeflection.Stability.psiBound
#print axioms LightDeflection.Stability.chiGrowth
#print axioms LightDeflection.Stability.maximum
#print axioms LightDeflection.Stability.nextPeak
#print axioms LightDeflection.Stability.amplification
#print axioms LightDeflection.Stability.phaseCap
#print axioms LightDeflection.Stability.bathRange
#print axioms LightDeflection.Stability.headLower
#print axioms LightDeflection.Stability.unitAlpha
#print axioms LightDeflection.Stability.bathCap
#print axioms LightDeflection.Stability.bathBox
#print axioms LightDeflection.Stability.offsetBound
#print axioms LightDeflection.Stability.atPair
#print axioms LightDeflection.Stability.pairBox
#print axioms LightDeflection.Stability.triggered
#print axioms LightDeflection.Stability.fixedGrowth
#print axioms LightDeflection.Stability.referenceSize
#print axioms LightDeflection.Stability.noUniformControl
#print axioms LightDeflection.Stability.slowLaunch
#print axioms LightDeflection.Stability.onSiteFloor
#print axioms LightDeflection.Stability.energyFloor
#print axioms LightDeflection.Stability.largeSite
#print axioms LightDeflection.Stability.readLarge
#print axioms LightDeflection.Stability.nativeFailure
#print axioms LightDeflection.PairReflection.innerSwap
#print axioms LightDeflection.PairReflection.outerSwap
#print axioms LightDeflection.PairReflection.pairMirror
#print axioms LightDeflection.PairReflection.expandMirror
#print axioms LightDeflection.PairReflection.supportMirror
#print axioms LightDeflection.PairReflection.driftSquare
#print axioms LightDeflection.PairReflection.anti
#print axioms LightDeflection.PairReflection.symmetric
#print axioms LightDeflection.PairReflection.splitLeft
#print axioms LightDeflection.PairReflection.splitRight
#print axioms LightDeflection.PairReflection.oddPart
#print axioms LightDeflection.PairReflection.restPrior
#print axioms LightDeflection.PairReflection.restMirror
#print axioms LightDeflection.PairReflection.evenRest
#print axioms LightDeflection.PairReflection.restZero
#print axioms LightDeflection.PairReflection.fixedCenter
#print axioms LightDeflection.PairReflection.localVariation
#print axioms LightDeflection.PairReflection.driftSlope
#print axioms LightDeflection.PairReflection.chargeSlope
#print axioms LightDeflection.PairReflection.positive
#print axioms LightDeflection.PairReflection.responseExact
#print axioms LightDeflection.PairReflection.releaseExact
#print axioms LightDeflection.PairReflection.recordSlope
#print axioms LightDeflection.PairReflection.releaseSlope
#print axioms LightDeflection.PairReflection.splitPlus
#print axioms LightDeflection.PairReflection.momentPair
#print axioms LightDeflection.PairReflection.motionLaw
#print axioms LightDeflection.PairReflection.freeStep
#print axioms LightDeflection.PairReflection.freeWindow
#print axioms LightDeflection.PairReflection.productCost
#print axioms LightDeflection.PairReflection.bondCost
#print axioms LightDeflection.PairReflection.price
#print axioms LightDeflection.PairReflection.windowCost
#print axioms LightDeflection.PairReflection.squarePrice
#print axioms LightDeflection.PairReflection.costPos
#print axioms LightDeflection.PairReflection.displacementCost
#print axioms LightDeflection.PairReflection.gauge
#print axioms LightDeflection.PairReflection.normalized
#print axioms LightDeflection.PairReflection.responseBound
#print axioms LightDeflection.PairReflection.comparison
#print axioms LightDeflection.PairReflection.releaseCost
#print axioms LightDeflection.OpticalReflection.evolveStep
#print axioms LightDeflection.OpticalReflection.fixedStart
#print axioms LightDeflection.OpticalReflection.regularWave
#print axioms LightDeflection.OpticalReflection.slopeStep
#print axioms LightDeflection.OpticalReflection.response
#print axioms LightDeflection.OpticalReflection.linkSlope
#print axioms LightDeflection.OpticalReflection.scanSlope
#print axioms LightDeflection.OpticalReflection.scanAdd
#print axioms LightDeflection.OpticalReflection.screenSym
#print axioms LightDeflection.OpticalReflection.control
#print axioms LightDeflection.OpticalReflection.symmetricNull
#print axioms LightDeflection.OpticalReflection.splitDrive
#print axioms LightDeflection.OpticalReflection.netSlope
#print axioms LightDeflection.OpticalReflection.readEq
#print axioms LightDeflection.OpticalReflection.turnEq
#print axioms LightDeflection.OpticalReflection.comparison
#print axioms LightDeflection.OpticalReflection.Estimate.product
#print axioms LightDeflection.OpticalReflection.Estimate.empty
#print axioms LightDeflection.OpticalReflection.Estimate.combine
#print axioms LightDeflection.OpticalReflection.Estimate.scale
#print axioms LightDeflection.OpticalReflection.Estimate.diff
#print axioms LightDeflection.OpticalReflection.Estimate.total
#print axioms LightDeflection.OpticalReflection.Estimate.diagonal
#print axioms LightDeflection.OpticalReflection.linkBound
#print axioms LightDeflection.OpticalReflection.scanBound
#print axioms LightDeflection.OpticalReflection.readBound
#print axioms LightDeflection.OpticalReflection.directionBound
#print axioms LightDeflection.OpticalReflection.beamBound
#print axioms LightDeflection.OpticalReflection.physicalBound
#print axioms LightDeflection.OpticalReflection.necessary
#print axioms LightDeflection.OpticalReflection.excludesFour
#print axioms LightDeflection.Escape.nonneg
#print axioms LightDeflection.Escape.cap
#print axioms LightDeflection.Escape.gram
#print axioms LightDeflection.Escape.pairLower
#print axioms LightDeflection.Escape.halfLink
#print axioms LightDeflection.Escape.areaFloor
#print axioms LightDeflection.Escape.springFloor
#print axioms LightDeflection.Escape.projected
#print axioms LightDeflection.Escape.chiRow
#print axioms LightDeflection.Escape.psiRow
#print axioms LightDeflection.Escape.well
#print axioms LightDeflection.Escape.accelerate
#print axioms LightDeflection.Escape.quiet
#print axioms LightDeflection.Escape.peak
#print axioms LightDeflection.Escape.escape
#print axioms LightDeflection.Escape.top
#print axioms LightDeflection.Escape.chiSize
#print axioms LightDeflection.Escape.power
#print axioms LightDeflection.Escape.strong
#print axioms LightDeflection.Escape.peaks
#print axioms LightDeflection.Escape.alignment
#print axioms LightDeflection.Escape.firstWell
#print axioms LightDeflection.Escape.crosses
#print axioms LightDeflection.Escape.highAmplitude
#print axioms LightDeflection.Escape.firstHit
#print axioms LightDeflection.Escape.growth
#print axioms LightDeflection.Escape.potential
#print axioms LightDeflection.Escape.total
#print axioms LightDeflection.Escape.expensive
#print axioms LightDeflection.Escape.noExcursion
#print axioms LightDeflection.Escape.event
#print axioms LightDeflection.Escape.failure
#print axioms LightDeflection.Escape.safe
#print axioms LightDeflection.Escape.boundedIff
#print axioms LightDeflection.LaunchEdge.quietStart
#print axioms LightDeflection.LaunchEdge.seed
#print axioms LightDeflection.LaunchEdge.stockEq
#print axioms LightDeflection.LaunchEdge.fixed
#print axioms LightDeflection.LaunchEdge.splitEnergy
#print axioms LightDeflection.LaunchEdge.bondPos
#print axioms LightDeflection.LaunchEdge.bulkPos
#print axioms LightDeflection.LaunchEdge.edgePos
#print axioms LightDeflection.LaunchEdge.cutCost
#print axioms LightDeflection.LaunchEdge.leverStep
#print axioms LightDeflection.LaunchEdge.energySum
#print axioms LightDeflection.LaunchEdge.boundary
#print axioms LightDeflection.LaunchEdge.chord
#print axioms LightDeflection.LaunchEdge.advanceAngle
#print axioms LightDeflection.LaunchEdge.axisBound
#print axioms LightDeflection.LaunchEdge.changeBound
#print axioms LightDeflection.LaunchEdge.nearBond
#print axioms LightDeflection.LaunchEdge.insideBound
#print axioms LightDeflection.LaunchEdge.bulkBound
#print axioms LightDeflection.LaunchEdge.insideSum
#print axioms LightDeflection.LaunchEdge.diagonal
#print axioms LightDeflection.LaunchEdge.idle
#print axioms LightDeflection.LaunchEdge.routeBound
#print axioms LightDeflection.LaunchEdge.directed
#print axioms LightDeflection.LaunchEdge.nonempty
#print axioms LightDeflection.LaunchEdge.bound
#print axioms LightDeflection.LaunchEdge.positive
#print axioms LightDeflection.LaunchEdge.temporal
#print axioms LightDeflection.LaunchEdge.smallPhase
#print axioms LightDeflection.LaunchEdge.shares
#print axioms LightDeflection.LaunchEdge.fixedScale
#print axioms LightDeflection.LaunchEdge.expandAt
#print axioms LightDeflection.LaunchEdge.spring
#print axioms LightDeflection.LaunchEdge.update
#print axioms LightDeflection.LaunchEdge.projectHalf
#print axioms LightDeflection.LaunchEdge.projectLinks
#print axioms LightDeflection.LaunchEdge.flowLaw
#print axioms LightDeflection.LaunchEdge.move
#print axioms LightDeflection.LaunchEdge.startForce
#print axioms LightDeflection.LaunchEdge.initialStep
#print axioms LightDeflection.LaunchEdge.carried
#print axioms LightDeflection.LaunchEdge.displacement
#print axioms LightDeflection.LaunchEdge.firstRate
#print axioms LightDeflection.LaunchEdge.wholeRate
#print axioms LightDeflection.LaunchEdge.sameTotal
#print axioms LightDeflection.LaunchEdge.launchLimit

#print axioms LightDeflection.CorePassage.clipped
#print axioms LightDeflection.CorePassage.contraction
#print axioms LightDeflection.CorePassage.positive
#print axioms LightDeflection.CorePassage.project
#print axioms LightDeflection.CorePassage.layer
#print axioms LightDeflection.CorePassage.transfer
#print axioms LightDeflection.CorePassage.endpoint
#print axioms LightDeflection.CorePassage.passage
#print axioms LightDeflection.CorePassage.locked
#print axioms LightDeflection.CorePassage.floor
#print axioms LightDeflection.CorePassage.noSmoothPassage

#print axioms LightDeflection.MetricTransfer.compact
#print axioms LightDeflection.MetricTransfer.agree
#print axioms LightDeflection.MetricTransfer.sameCharge
#print axioms LightDeflection.MetricTransfer.copied
#print axioms LightDeflection.MetricTransfer.currentEq
#print axioms LightDeflection.MetricTransfer.noForceReading
#print axioms LightDeflection.MetricTransfer.bathLink
#print axioms LightDeflection.MetricTransfer.ambient
#print axioms LightDeflection.MetricTransfer.ambientFloor
#print axioms LightDeflection.MetricTransfer.deficit
#print axioms LightDeflection.MetricTransfer.raised
#print axioms LightDeflection.MetricTransfer.lost
#print axioms LightDeflection.MetricTransfer.conservedDeficit
#print axioms LightDeflection.MetricTransfer.neighbor
#print axioms LightDeflection.MetricTransfer.liftLap
#print axioms LightDeflection.MetricTransfer.liftStep
#print axioms LightDeflection.MetricTransfer.trainLink
#print axioms LightDeflection.MetricTransfer.trainFree
#print axioms LightDeflection.MetricTransfer.cap
#print axioms LightDeflection.MetricTransfer.target
#print axioms LightDeflection.MetricTransfer.shifted
#print axioms LightDeflection.MetricTransfer.wrongSign
#print axioms LightDeflection.MetricTransfer.notPair
#print axioms LightDeflection.MetricTransfer.block
#print axioms LightDeflection.MetricTransfer.subtractPlane
#print axioms LightDeflection.MetricTransfer.shiftError
#print axioms LightDeflection.MetricTransfer.cutGap
#print axioms LightDeflection.MetricTransfer.sameArea
#print axioms LightDeflection.MetricTransfer.retainedLink
#print axioms LightDeflection.MetricTransfer.restored
#print axioms LightDeflection.MetricTransfer.correction
#print axioms LightDeflection.MetricTransfer.cannotRetain
#print axioms LightDeflection.MetricTransfer.controlCorrection
#print axioms LightDeflection.MetricTransfer.correctionChi
#print axioms LightDeflection.MetricTransfer.mixedStart
#print axioms LightDeflection.MetricTransfer.sameFirstFlow
#print axioms LightDeflection.MetricTransfer.mixedRows
#print axioms LightDeflection.MetricTransfer.extraSlope
#print axioms LightDeflection.MetricTransfer.stronger
#print axioms LightDeflection.MetricTransfer.alternatives

#print axioms LightDeflection.MixedOnset.valid
#print axioms LightDeflection.MixedOnset.amountEq
#print axioms LightDeflection.MixedOnset.firstArea
#print axioms LightDeflection.MixedOnset.firstDrift
#print axioms LightDeflection.MixedOnset.shell
#print axioms LightDeflection.MixedOnset.compare
#print axioms LightDeflection.MixedOnset.negative
#print axioms LightDeflection.MixedOnset.outward
#print axioms LightDeflection.MixedOnset.shapes
#print axioms LightDeflection.MixedOnset.component
#print axioms LightDeflection.MixedOnset.projected
#print axioms LightDeflection.MixedOnset.launchRegular
#print axioms LightDeflection.MixedOnset.slopeEq
#print axioms LightDeflection.MixedOnset.verdict
#print axioms LightDeflection.MixedOnset.positionStart
#print axioms LightDeflection.MixedOnset.positionOne
#print axioms LightDeflection.MixedOnset.positionTwo
#print axioms LightDeflection.CoreOnset.smooth
#print axioms LightDeflection.CoreOnset.support
#print axioms LightDeflection.CoreOnset.fixedPeak
#print axioms LightDeflection.CoreOnset.rowPair
#print axioms LightDeflection.CoreOnset.row
#print axioms LightDeflection.CoreOnset.localSlope
#print axioms LightDeflection.CoreOnset.falls
#print axioms LightDeflection.CoreOnset.bound
#print axioms LightDeflection.CoreOnset.centerOut
#print axioms LightDeflection.CoreOnset.decrease
#print axioms LightDeflection.CoreOnset.dimmer
#print axioms LightDeflection.CoreOnset.noRigidShift
#print axioms LightDeflection.CoreSplit.planar
#print axioms LightDeflection.CoreSplit.packetPlane
#print axioms LightDeflection.CoreSplit.fields
#print axioms LightDeflection.CoreSplit.onset
#print axioms LightDeflection.CoreSplit.regularAt
#print axioms LightDeflection.CoreSplit.outside
#print axioms LightDeflection.CoreSplit.confined
#print axioms LightDeflection.CoreSplit.separate
#print axioms LightDeflection.CoreSplit.breaks
#print axioms LightDeflection.CoreSplit.derivative
#print axioms LightDeflection.CoreSplit.opposite
#print axioms LightDeflection.CoreSplit.reversal
#print axioms LightDeflection.CoreSplit.gain
#print axioms LightDeflection.CoreSplit.reshaped
#print axioms LightDeflection.ChargeTurn.step
#print axioms LightDeflection.ChargeTurn.window
#print axioms LightDeflection.ChargeTurn.second
#print axioms LightDeflection.ChargeTurn.derivative
#print axioms LightDeflection.ChargeTurn.axial
#print axioms LightDeflection.ChargeTurn.decreases
#print axioms LightDeflection.ChargeTurn.zero
#print axioms LightDeflection.ChargeTurn.rebound
#print axioms LightDeflection.ChargeTurn.partialReturn
#print axioms LightDeflection.ChargeRecovery.crosses
#print axioms LightDeflection.ChargeRecovery.windowSlope
#print axioms LightDeflection.ChargeRecovery.beats
#print axioms LightDeflection.ChargeRecovery.recovery
#print axioms LightDeflection.ChargeRecovery.remaining
#print axioms LightDeflection.ChargeRecovery.dragMono
#print axioms LightDeflection.ChargeRecovery.protectedWindow

#print axioms LightDeflection.ChargeReversal.back
#print axioms LightDeflection.ChargeReversal.breaksBudget
#print axioms LightDeflection.ChargeReversal.fullChart
#print axioms LightDeflection.ChargeReversal.mean
#print axioms LightDeflection.ChargeReversal.weighted
#print axioms LightDeflection.ChargeReversal.outwardMean
#print axioms LightDeflection.ChargeReversal.mismatch
#print axioms LightDeflection.ChargeReversal.endpoints
#print axioms LightDeflection.ChargeReversal.requiredGrowth
#print axioms LightDeflection.ChargeReversal.noBoundedCalibration
#print axioms LightDeflection.ChargeReversal.relativePhase
#print axioms LightDeflection.ChargeReversal.split
#print axioms LightDeflection.ChargeReversal.uniform
#print axioms LightDeflection.ChargeReversal.rotorDerivative
#print axioms LightDeflection.ChargeReversal.clockSplit
#print axioms LightDeflection.ChargeReversal.aligned

#print axioms LightDeflection.CoreFit.orthogonal
#print axioms LightDeflection.CoreFit.uniqueFit
#print axioms LightDeflection.CoreFit.shifted
#print axioms LightDeflection.CoreFit.response
#print axioms LightDeflection.CoreFit.calibrated
#print axioms LightDeflection.CoreFit.separate
#print axioms LightDeflection.CoreFit.smooth
#print axioms LightDeflection.CoreFit.first
#print axioms LightDeflection.CoreFit.profileSplit
#print axioms LightDeflection.CoreFit.intensityDerivative
#print axioms LightDeflection.CoreFit.bendDerivative
#print axioms LightDeflection.CoreFit.chargeDerivative
#print axioms LightDeflection.CoreFit.removes
#print axioms LightDeflection.CoreFit.jitter
#print axioms LightDeflection.CoreFit.robust
#print axioms LightDeflection.CoreFit.signs
#print axioms LightDeflection.CoreFit.movingWindow
#print axioms LightDeflection.CoreFit.matched
#print axioms LightDeflection.CoreFit.blocks
#print axioms LightDeflection.CoreFit.noPeriodicExplanation
#print axioms LightDeflection.CoreFit.gainFree
#print axioms LightDeflection.CoreFit.blockMean
#print axioms LightDeflection.CoreFit.blockError
#print axioms LightDeflection.CoreFit.sameLimit
#print axioms LightDeflection.CoreFit.chargeInward
#print axioms LightDeflection.CoreFit.opposite

#print axioms LightDeflection.Accumulated.impulseStep
#print axioms LightDeflection.Accumulated.travelStep
#print axioms LightDeflection.Accumulated.anchorStep
#print axioms LightDeflection.Accumulated.lastWeight
#print axioms LightDeflection.Accumulated.byParts
#print axioms LightDeflection.Accumulated.integrated
#print axioms LightDeflection.Accumulated.oriented
#print axioms LightDeflection.Accumulated.transpose
#print axioms LightDeflection.Accumulated.weightStep
#print axioms LightDeflection.Accumulated.doublet
#print axioms LightDeflection.Accumulated.measure
#print axioms LightDeflection.Accumulated.lightLaw
#print axioms LightDeflection.Accumulated.matterLaw
#print axioms LightDeflection.Accumulated.comparison
#print axioms LightDeflection.Accumulated.physical
#print axioms LightDeflection.Accumulated.direct
#print axioms LightDeflection.Accumulated.actionBound
#print axioms LightDeflection.Accumulated.planeBound
#print axioms LightDeflection.Accumulated.spanBound
#print axioms LightDeflection.Accumulated.ceiling
#print axioms LightDeflection.Accumulated.quotient
#print axioms LightDeflection.Accumulated.calibrated
#print axioms LightDeflection.Accumulated.decision
#print axioms LightDeflection.Accumulated.excludes

#print axioms LightDeflection.SharedShear.relative
#print axioms LightDeflection.SharedShear.phaseRate
#print axioms LightDeflection.SharedShear.contraction
#print axioms LightDeflection.SharedShear.projected
#print axioms LightDeflection.SharedShear.launchNull
#print axioms LightDeflection.SharedShear.driveSplit
#print axioms LightDeflection.SharedShear.actual
#print axioms LightDeflection.SharedShear.screenSplit
#print axioms LightDeflection.SharedShear.lightSplit
#print axioms LightDeflection.SharedShear.screenEstimate
#print axioms LightDeflection.SharedShear.spanEstimate
#print axioms LightDeflection.SharedShear.lightBound
#print axioms LightDeflection.SharedShear.bodySplit
#print axioms LightDeflection.SharedShear.splitGap
#print axioms LightDeflection.SharedShear.gauge
#print axioms LightDeflection.SharedShear.pairEstimate
#print axioms LightDeflection.SharedShear.endpointBound
#print axioms LightDeflection.SharedShear.bodyBound
#print axioms LightDeflection.SharedShear.reversed
#print axioms LightDeflection.SharedShear.directed
#print axioms LightDeflection.SharedShear.margin
#print axioms LightDeflection.SharedShear.physicalMargin
#print axioms LightDeflection.SharedShear.fromMatter
#print axioms LightDeflection.SharedShear.compare
#print axioms LightDeflection.SharedShear.exclude

#print axioms LightDeflection.ClockBend.native
#print axioms LightDeflection.ClockBend.controlMirror
#print axioms LightDeflection.ClockBend.antisymmetric
#print axioms LightDeflection.ClockBend.factorPos
#print axioms LightDeflection.ClockBend.spinLaw
#print axioms LightDeflection.ClockBend.nearSign
#print axioms LightDeflection.ClockBend.radialShape
#print axioms LightDeflection.ClockBend.exactLink
#print axioms LightDeflection.ClockBend.limitPos
#print axioms LightDeflection.ClockBend.combineAction
#print axioms LightDeflection.ClockBend.combineScreen
#print axioms LightDeflection.ClockBend.combine
#print axioms LightDeflection.ClockBend.separate
#print axioms LightDeflection.ClockBend.full
#print axioms LightDeflection.ClockBend.exactBound
#print axioms LightDeflection.ClockBend.inward
#print axioms LightDeflection.ClockBend.skewRead
#print axioms LightDeflection.ClockBend.contrast
#print axioms LightDeflection.ClockBend.stripShape
#print axioms LightDeflection.ClockBend.pathRate
#print axioms LightDeflection.ClockBend.pathTurn
#print axioms LightDeflection.ClockBend.fullPath
#print axioms LightDeflection.ClockBend.farError
#print axioms LightDeflection.ClockBend.physical
#print axioms LightDeflection.ClockBend.transfer
#print axioms LightDeflection.ClockBend.negligible
#print axioms LightDeflection.ClockBend.swap
#print axioms LightDeflection.ClockBend.stripSign
#print axioms LightDeflection.ClockBend.scalePos
#print axioms LightDeflection.ClockBend.midpoint

#print axioms LightDeflection.OpticalGain.contact
#print axioms LightDeflection.OpticalGain.quadrature
#print axioms LightDeflection.OpticalGain.zeroPhase
#print axioms LightDeflection.OpticalGain.measured
#print axioms LightDeflection.OpticalGain.add
#print axioms LightDeflection.OpticalGain.fromRemainder
#print axioms LightDeflection.OpticalGain.strict
#print axioms LightDeflection.OpticalGain.linkGain
#print axioms LightDeflection.OpticalGain.atCut

#print axioms LightDeflection.PulseResponse.diagonal
#print axioms LightDeflection.PulseResponse.control
#print axioms LightDeflection.PulseResponse.evolves
#print axioms LightDeflection.PulseResponse.densityRate
#print axioms LightDeflection.PulseResponse.phaseUnit
#print axioms LightDeflection.PulseResponse.seedPopulation
#print axioms LightDeflection.PulseResponse.seedSmooth
#print axioms LightDeflection.PulseResponse.allLayers
#print axioms LightDeflection.PulseResponse.nativeKick
#print axioms LightDeflection.PulseResponse.smoothKick
#print axioms LightDeflection.PulseResponse.alongInput
#print axioms LightDeflection.PulseResponse.allForces
#print axioms LightDeflection.PulseResponse.channelAdd
#print axioms LightDeflection.PulseResponse.parts
#print axioms LightDeflection.PulseResponse.remaining
#print axioms LightDeflection.PulseResponse.readAdd
#print axioms LightDeflection.PulseResponse.split
#print axioms LightDeflection.PulseResponse.physical
#print axioms LightDeflection.PulseResponse.radiusBound
#print axioms LightDeflection.PulseResponse.measuredPhase
#print axioms LightDeflection.PulseResponse.baseline
#print axioms LightDeflection.PulseResponse.response
#print axioms LightDeflection.PulseResponse.detector
#print axioms LightDeflection.PulseResponse.interval
#print axioms LightDeflection.PulseResponse.lowerLimit
#print axioms LightDeflection.PulseResponse.historySum
#print axioms LightDeflection.PulseResponse.pulseBond

#print axioms LightDeflection.PulseTail.cancel
#print axioms LightDeflection.PulseTail.collapse
#print axioms LightDeflection.PulseTail.discount
#print axioms LightDeflection.PulseTail.projected
#print axioms LightDeflection.PulseTail.late
#print axioms LightDeflection.PulseTail.shared
#print axioms LightDeflection.PulseTail.bond
#print axioms LightDeflection.PulseTail.receiver
#print axioms LightDeflection.PulseTail.slope
#print axioms LightDeflection.PulseTail.protection
#print axioms LightDeflection.PulseTail.reversalCost
#print axioms LightDeflection.PulseTail.survive
#print axioms LightDeflection.PulseTail.physical
#print axioms LightDeflection.PulseTail.persistence
#print axioms LightDeflection.PulseTail.oddResponse
#print axioms LightDeflection.PulseTail.same
#print axioms LightDeflection.PulseTail.contrast
#print axioms LightDeflection.PulseTail.earlyPositive
#print axioms LightDeflection.PulseTail.resolve
#print axioms LightDeflection.PulseTail.localReading
#print axioms LightDeflection.PulseTail.positiveLink

#print axioms LightDeflection.PulseFront.outside
#print axioms LightDeflection.PulseFront.boundaryOnly
#print axioms LightDeflection.PulseFront.atFront
#print axioms LightDeflection.PulseFront.forward
#print axioms LightDeflection.PulseFront.centerTip
#print axioms LightDeflection.PulseFront.gapRate
#print axioms LightDeflection.PulseFront.gapFlip
#print axioms LightDeflection.PulseFront.reflect
#print axioms LightDeflection.PulseFront.paired
#print axioms LightDeflection.PulseFront.signedMoment
#print axioms LightDeflection.PulseFront.gapNonneg
#print axioms LightDeflection.PulseFront.eachCrossing
#print axioms LightDeflection.PulseFront.strictPlane
#print axioms LightDeflection.PulseFront.firstRate
#print axioms LightDeflection.PulseFront.outerRate
#print axioms LightDeflection.PulseFront.outwardRate
#print axioms LightDeflection.PulseFront.twoPlanes
#print axioms LightDeflection.PulseFront.beforeArrival
#print axioms LightDeflection.PulseFront.lateOnly
#print axioms LightDeflection.PulseFront.noEarlyMargin
#print axioms LightDeflection.PulseFront.cutoffMustGrow

#print axioms LightDeflection.PulseWake.independent
#print axioms LightDeflection.PulseWake.dark
#print axioms LightDeflection.PulseWake.firstSum
#print axioms LightDeflection.PulseWake.relay
#print axioms LightDeflection.PulseWake.spring
#print axioms LightDeflection.PulseWake.advanceLaw
#print axioms LightDeflection.PulseWake.initialMargin
#print axioms LightDeflection.PulseWake.directInward
#print axioms LightDeflection.PulseWake.positiveShape
#print axioms LightDeflection.PulseWake.forwardPaths
#print axioms LightDeflection.PulseWake.aligned
#print axioms LightDeflection.PulseWake.noPath
#print axioms LightDeflection.PulseWake.noOdd
#print axioms LightDeflection.PulseWake.scale
#print axioms LightDeflection.PulseWake.deepNeighbor
#print axioms LightDeflection.PulseWake.projection
#print axioms LightDeflection.PulseWake.splitForce
#print axioms LightDeflection.PulseWake.allSprings
#print axioms LightDeflection.PulseWake.springInward
#print axioms LightDeflection.PulseWake.coupled
#print axioms LightDeflection.PulseWake.measured
#print axioms LightDeflection.PulseWake.ahead
#print axioms LightDeflection.PulseWake.seedCap
#print axioms LightDeflection.PulseWake.rimCap
#print axioms LightDeflection.PulseWake.links
#print axioms LightDeflection.PulseWake.transverse
#print axioms LightDeflection.PulseWake.areaLink
#print axioms LightDeflection.PulseWake.areaCap
#print axioms LightDeflection.PulsePhase.size
#print axioms LightDeflection.PulsePhase.skewRate
#print axioms LightDeflection.PulsePhase.imPaths
#print axioms LightDeflection.PulsePhase.derivative
#print axioms LightDeflection.PulsePhase.perPath
#print axioms LightDeflection.PulsePhase.sector
#print axioms LightDeflection.PulsePhase.normSector
#print axioms LightDeflection.PulsePhase.mirrorNorm
#print axioms LightDeflection.PulsePhase.oddFactor
#print axioms LightDeflection.PulsePhase.projected
#print axioms LightDeflection.PulsePhase.crossing
#print axioms LightDeflection.PulsePhase.margin
#print axioms LightDeflection.PulsePhase.inward
#print axioms LightDeflection.PulsePhase.normalized
#print axioms LightDeflection.PulsePhase.axialZero
#print axioms LightDeflection.PulsePhase.edgeNumerator
#print axioms LightDeflection.PulsePhase.edge
#print axioms LightDeflection.PulsePhase.pair

#print axioms LightDeflection.PulseRecord.extend
#print axioms LightDeflection.PulseRecord.firstFlow
#print axioms LightDeflection.PulseRecord.matchSpring
#print axioms LightDeflection.PulseRecord.weightCap
#print axioms LightDeflection.PulseRecord.incoming
#print axioms LightDeflection.PulseRecord.row
#print axioms LightDeflection.PulseRecord.returned
#print axioms LightDeflection.PulseRecord.absorption
#print axioms LightDeflection.PulseRecord.lower
#print axioms LightDeflection.PulseRecord.storedPos
#print axioms LightDeflection.PulseRecord.planePos
#print axioms LightDeflection.PulseRecord.witness
#print axioms LightDeflection.PulseRecord.increase
#print axioms LightDeflection.PulseRecord.full
#print axioms LightDeflection.PulseRecord.weakForward
#print axioms LightDeflection.PulseRecord.earlySegment
#print axioms LightDeflection.PulseRecord.onAxis
#print axioms LightDeflection.PulseRecord.centered
#print axioms LightDeflection.PulseRecord.neutral
#print axioms LightDeflection.PulseRecord.outerMoment
#print axioms LightDeflection.PulseRecord.outerSlope
#print axioms LightDeflection.PulseRecord.finish
#print axioms LightDeflection.PulseRecord.allTerms
#print axioms LightDeflection.PulseRecord.raw
#print axioms LightDeflection.PulseRecord.oldSign
#print axioms LightDeflection.PulseRecord.credit
#print axioms LightDeflection.PulseRecord.knownNeg
#print axioms LightDeflection.PulseRecord.near
#print axioms LightDeflection.PulseRecord.farRate
#print axioms LightDeflection.PulseRecord.complete
#print axioms LightDeflection.PulseRecord.turnTest
#print axioms LightDeflection.PulseRecord.required
#print axioms LightDeflection.PulseRecord.tipLoss
#print axioms LightDeflection.PulseRecord.single
#print axioms LightDeflection.PulseRecord.outerCap
#print axioms LightDeflection.PulseRecord.allDistances

#print axioms LightDeflection.PulseSlice.offsetSum
#print axioms LightDeflection.PulseSlice.contrastOff
#print axioms LightDeflection.PulseSlice.below
#print axioms LightDeflection.PulseSlice.sumBelow
#print axioms LightDeflection.PulseSlice.fromBelow
#print axioms LightDeflection.PulseSlice.above
#print axioms LightDeflection.PulseSlice.fromAbove
#print axioms LightDeflection.PulseSlice.sixth
#print axioms LightDeflection.PulseSlice.upper
#print axioms LightDeflection.PulseSlice.lower
#print axioms LightDeflection.PulseSlice.atBack
#print axioms LightDeflection.PulseSlice.noSide
#print axioms LightDeflection.PulseSlice.reduce
#print axioms LightDeflection.PulseSlice.interior
#print axioms LightDeflection.PulseSlice.springLayer
#print axioms LightDeflection.PulseSlice.oldLayer
#print axioms LightDeflection.PulseSlice.dotGain
#print axioms LightDeflection.PulseSlice.feedZero
#print axioms LightDeflection.PulseSlice.halfArm
#print axioms LightDeflection.PulseSlice.mixedRow
#print axioms LightDeflection.PulseSlice.mixed
#print axioms LightDeflection.PulseSlice.deeper
#print axioms LightDeflection.PulseSlice.response
#print axioms LightDeflection.PulseSlice.launch
#print axioms LightDeflection.PulseSlice.springRate
#print axioms LightDeflection.PulseSlice.rateLaw
#print axioms LightDeflection.PulseSlice.ray
#print axioms LightDeflection.PulseSlice.path
#print axioms LightDeflection.PulseSlice.longOnly
#print axioms LightDeflection.PulseSlice.orders
#print axioms LightDeflection.PulseSlice.ratio
#print axioms LightDeflection.PulseSlice.springExact
#print axioms LightDeflection.PulseSlice.fifth
#print axioms LightDeflection.PulseSlice.blend
#print axioms LightDeflection.PulseSlice.outerFeed
#print axioms LightDeflection.PulseSlice.innerFeed
#print axioms LightDeflection.PulseSlice.firstNeg
#print axioms LightDeflection.PulseSlice.both
#print axioms LightDeflection.PulseSlice.floorBound
#print axioms LightDeflection.PulseSlice.rangeBound
#print axioms LightDeflection.PulseSlice.centerPrior
#print axioms LightDeflection.PulseSlice.priorLayer
#print axioms LightDeflection.PulseSlice.carry
#print axioms LightDeflection.PulseSlice.localBalance
#print axioms LightDeflection.PulseSlice.history
#print axioms LightDeflection.PulseSlice.middle
#print axioms LightDeflection.PulseSlice.signed
#print axioms LightDeflection.PulseSlice.direction
#print axioms LightDeflection.PulseSlice.denominators
#print axioms LightDeflection.PulseSlice.scaled
#print axioms LightDeflection.PulseSlice.limits
#print axioms LightDeflection.PulseSlice.turning
#print axioms LightDeflection.PulseSlice.needForce
#print axioms LightDeflection.PulseSlice.boundary
#print axioms LightDeflection.PulseSlice.endOff
#print axioms LightDeflection.PulseSlice.difference
#print axioms LightDeflection.PulseSlice.stack
#print axioms LightDeflection.PulseSlice.observed

#print axioms LightDeflection.PulseRegulation.planar
#print axioms LightDeflection.PulseRegulation.shapeBound
#print axioms LightDeflection.PulseRegulation.small
#print axioms LightDeflection.PulseRegulation.initialGap
#print axioms LightDeflection.PulseRegulation.lapBound
#print axioms LightDeflection.PulseRegulation.axis
#print axioms LightDeflection.PulseRegulation.pairDensity
#print axioms LightDeflection.PulseRegulation.densities
#print axioms LightDeflection.PulseRegulation.weightBounds
#print axioms LightDeflection.PulseRegulation.diagonal
#print axioms LightDeflection.PulseRegulation.update
#print axioms LightDeflection.PulseRegulation.symmetry
#print axioms LightDeflection.PulseRegulation.localDensity
#print axioms LightDeflection.PulseRegulation.splitLocal
#print axioms LightDeflection.PulseRegulation.directRate
#print axioms LightDeflection.PulseRegulation.sourceRate
#print axioms LightDeflection.PulseRegulation.oddUpdate
#print axioms LightDeflection.PulseRegulation.project
#print axioms LightDeflection.PulseRegulation.balance
#print axioms LightDeflection.PulseRegulation.backSide
#print axioms LightDeflection.PulseRegulation.pathDifference
#print axioms LightDeflection.PulseRegulation.priorExact
#print axioms LightDeflection.PulseRegulation.weighted
#print axioms LightDeflection.PulseRegulation.sharp
#print axioms LightDeflection.PulseRegulation.positive
#print axioms LightDeflection.PulseRegulation.posBound
#print axioms LightDeflection.PulseRegulation.greenStep
#print axioms LightDeflection.PulseRegulation.greenBack
#print axioms LightDeflection.PulseRegulation.halfGreen
#print axioms LightDeflection.PulseRegulation.halfBack
#print axioms LightDeflection.PulseRegulation.sideBound
#print axioms LightDeflection.PulseRegulation.axialBound
#print axioms LightDeflection.PulseRegulation.factorBounds
#print axioms LightDeflection.PulseRegulation.localBounds
#print axioms LightDeflection.PulseRegulation.splitLayer
#print axioms LightDeflection.PulseRegulation.layerBounds
#print axioms LightDeflection.PulseRegulation.inward
#print axioms LightDeflection.PulseRegulation.direction
#print axioms LightDeflection.PulseRegulation.necessary

#print axioms LightDeflection.PulseOverlap.atZero
#print axioms LightDeflection.PulseOverlap.directRate
#print axioms LightDeflection.PulseOverlap.onAxis
#print axioms LightDeflection.PulseOverlap.field
#print axioms LightDeflection.PulseOverlap.longRate
#print axioms LightDeflection.PulseOverlap.skewLong
#print axioms LightDeflection.PulseOverlap.total
#print axioms LightDeflection.PulseOverlap.twoTerms
#print axioms LightDeflection.PulseOverlap.response
#print axioms LightDeflection.PulseOverlap.clockBound
#print axioms LightDeflection.PulseOverlap.linkBound
#print axioms LightDeflection.PulseOverlap.sign
#print axioms LightDeflection.PulseOverlap.pairProjection
#print axioms LightDeflection.PulseOverlap.alignment
#print axioms LightDeflection.PulseOverlap.shape
#print axioms LightDeflection.PulseOverlap.transfer
#print axioms LightDeflection.PulseOverlap.mixRow
#print axioms LightDeflection.PulseOverlap.mixArea
#print axioms LightDeflection.PulseOverlap.signs
#print axioms LightDeflection.PulseOverlap.backUpper
#print axioms LightDeflection.PulseOverlap.backLimit
#print axioms LightDeflection.PulseOverlap.localFloor
#print axioms LightDeflection.PulseOverlap.strict
#print axioms LightDeflection.PulseOverlap.projSplit
#print axioms LightDeflection.PulseOverlap.mixSplit
#print axioms LightDeflection.PulseOverlap.lossSplit
#print axioms LightDeflection.PulseOverlap.sourceBounds
#print axioms LightDeflection.PulseOverlap.strengthens
#print axioms LightDeflection.PulseOverlap.comparison
#print axioms LightDeflection.PulseOverlap.direction
#print axioms LightDeflection.PulseOverlap.records
#print axioms LightDeflection.PulseOverlap.remainderExact
#print axioms LightDeflection.PulseOverlap.requirement

#print axioms LightDeflection.PulseInteractions.rotor
#print axioms LightDeflection.PulseInteractions.psiSeed
#print axioms LightDeflection.PulseInteractions.seedLaw
#print axioms LightDeflection.PulseInteractions.densityLaw
#print axioms LightDeflection.PulseInteractions.wellLaw
#print axioms LightDeflection.PulseInteractions.wedgeLaw
#print axioms LightDeflection.PulseInteractions.lapLaw
#print axioms LightDeflection.PulseInteractions.adjLaw
#print axioms LightDeflection.PulseInteractions.chain
#print axioms LightDeflection.PulseInteractions.native
#print axioms LightDeflection.PulseInteractions.weightLaw
#print axioms LightDeflection.PulseInteractions.bondsLaw
#print axioms LightDeflection.PulseInteractions.actual
#print axioms LightDeflection.PulseInteractions.derivativeStep
#print axioms LightDeflection.PulseInteractions.combined
#print axioms LightDeflection.PulseInteractions.split
#print axioms LightDeflection.PulseInteractions.thirdLaw
#print axioms LightDeflection.PulseInteractions.fourthLaw
#print axioms LightDeflection.PulseInteractions.pairLaw
#print axioms LightDeflection.PulseInteractions.inactive
#print axioms LightDeflection.PulseInteractions.pairZero
#print axioms LightDeflection.PulseInteractions.mirrorPool
#print axioms LightDeflection.PulseInteractions.single
#print axioms LightDeflection.PulseInteractions.symmetric
#print axioms LightDeflection.PulseInteractions.poolControl
#print axioms LightDeflection.PulseInteractions.productLaw
#print axioms LightDeflection.PulseInteractions.fifthLaw
#print axioms LightDeflection.PulseInteractions.three
#print axioms LightDeflection.PulseInteractions.exactTotal
#print axioms LightDeflection.PulseInteractions.direction
#print axioms LightDeflection.PulseInteractions.absolute
#print axioms LightDeflection.PulseInteractions.initialBounds
#print axioms LightDeflection.PulseInteractions.geometry
#print axioms LightDeflection.PulseInteractions.poolBound
#print axioms LightDeflection.PulseInteractions.transverseBound
#print axioms LightDeflection.PulseInteractions.combinedWeight
#print axioms LightDeflection.PulseInteractions.combineFirst
#print axioms LightDeflection.PulseInteractions.fifthBound
#print axioms LightDeflection.PulseInteractions.estimate
#print axioms LightDeflection.PulseInteractions.combinedBound
#print axioms LightDeflection.PulseInteractions.necessary
#print axioms LightDeflection.PulseInteractions.raw
#print axioms LightDeflection.PulseInteractions.fold
#print axioms LightDeflection.PulseInteractions.support
#print axioms LightDeflection.PulseInteractions.six
#print axioms LightDeflection.PulseInteractions.exactAngle
#print axioms LightDeflection.PulseInteractions.inward

#print axioms LightDeflection.PulseRatio.energyPos
#print axioms LightDeflection.PulseRatio.offPower
#print axioms LightDeflection.PulseRatio.weights
#print axioms LightDeflection.PulseRatio.crossing
#print axioms LightDeflection.PulseRatio.oldRead
#print axioms LightDeflection.PulseRatio.nextRead
#print axioms LightDeflection.PulseRatio.nearLower
#print axioms LightDeflection.PulseRatio.late
#print axioms LightDeflection.PulseRatio.lastSpring
#print axioms LightDeflection.PulseRatio.endCost
#print axioms LightDeflection.PulseRatio.tipEnergy
#print axioms LightDeflection.PulseRatio.tipBound
#print axioms LightDeflection.PulseRatio.farUpper
#print axioms LightDeflection.PulseRatio.flank
#print axioms LightDeflection.PulseRatio.ratio
#print axioms LightDeflection.PulseRatio.middleWeight
#print axioms LightDeflection.PulseRatio.deviation
#print axioms LightDeflection.PulseRatio.projection
#print axioms LightDeflection.PulseRatio.projectedSum
#print axioms LightDeflection.PulseRatio.signedBase
#print axioms LightDeflection.PulseRatio.combined
#print axioms LightDeflection.PulseRatio.combinedUpper
#print axioms LightDeflection.PulseRatio.mustOvercome
#print axioms LightDeflection.PulseRatio.cancellation
#print axioms LightDeflection.PulseRatio.residualBound
#print axioms LightDeflection.PulseRatio.signRule
#print axioms LightDeflection.PulseRatio.interval
#print axioms LightDeflection.PulseRatio.inwardCriterion
#print axioms LightDeflection.PulseRatio.outwardCriterion
#print axioms LightDeflection.PulseRatio.onAxis
#print axioms LightDeflection.PulseRatio.centeredSum

#print axioms LightDeflection.PulseSource.physical
#print axioms LightDeflection.PulseSource.R.add
#print axioms LightDeflection.PulseSource.R.sub
#print axioms LightDeflection.PulseSource.R.scale
#print axioms LightDeflection.PulseSource.R.neg
#print axioms LightDeflection.PulseSource.R.div
#print axioms LightDeflection.PulseSource.R.sum
#print axioms LightDeflection.PulseSource.R.zero
#print axioms LightDeflection.PulseSource.R.cx
#print axioms LightDeflection.PulseSource.C.add
#print axioms LightDeflection.PulseSource.C.sub
#print axioms LightDeflection.PulseSource.C.scale
#print axioms LightDeflection.PulseSource.C.right
#print axioms LightDeflection.PulseSource.C.neg
#print axioms LightDeflection.PulseSource.C.div
#print axioms LightDeflection.PulseSource.C.conj
#print axioms LightDeflection.PulseSource.C.dot
#print axioms LightDeflection.PulseSource.C.sum
#print axioms LightDeflection.PulseSource.C.zero
#print axioms LightDeflection.PulseSource.entry
#print axioms LightDeflection.PulseSource.neighbor
#print axioms LightDeflection.PulseSource.start
#print axioms LightDeflection.PulseSource.densitySum
#print axioms LightDeflection.PulseSource.exteriorSum
#print axioms LightDeflection.PulseSource.adjFirst
#print axioms LightDeflection.PulseSource.adjLast
#print axioms LightDeflection.PulseSource.lapSum
#print axioms LightDeflection.PulseSource.stepSum
#print axioms LightDeflection.PulseSource.propagate
#print axioms LightDeflection.PulseSource.reflectStep
#print axioms LightDeflection.PulseSource.reflectInput
#print axioms LightDeflection.PulseSource.reflectedRate
#print axioms LightDeflection.PulseSource.swap
#print axioms LightDeflection.PulseSource.sidePhysical
#print axioms LightDeflection.PulseSource.inMirror
#print axioms LightDeflection.PulseSource.sideSum
#print axioms LightDeflection.PulseSource.original
#print axioms LightDeflection.PulseSource.readSum
#print axioms LightDeflection.PulseSource.scoreSum
#print axioms LightDeflection.PulseSource.antisymmetric
#print axioms LightDeflection.PulseSource.kernel
#print axioms LightDeflection.PulseSource.weightPos
#print axioms LightDeflection.PulseSource.excess
#print axioms LightDeflection.PulseSource.overcome
#print axioms LightDeflection.PulseSource.exactStencil
#print axioms LightDeflection.PulseSource.nested
#print axioms LightDeflection.PulseSource.sideLt
#print axioms LightDeflection.PulseSource.spreadInner
#print axioms LightDeflection.PulseSource.spreadRange
#print axioms LightDeflection.PulseSource.row
#print axioms LightDeflection.PulseSource.injective
#print axioms LightDeflection.PulseSource.transpose
#print axioms LightDeflection.PulseSource.cancel
#print axioms LightDeflection.PulseSource.boundary
#print axioms LightDeflection.PulseSource.offPole
#print axioms LightDeflection.PulseSource.clearance
#print axioms LightDeflection.PulseSource.inward
#print axioms LightDeflection.PulseSource.quietStep
#print axioms LightDeflection.PulseSource.quietInput
#print axioms LightDeflection.PulseSource.quietAt
#print axioms LightDeflection.PulseSource.outside
#print axioms LightDeflection.PulseSource.edgeLaw
#print axioms LightDeflection.PulseSource.couplingNonneg
#print axioms LightDeflection.PulseSource.weightNonneg
#print axioms LightDeflection.PulseSource.allTerms
#print axioms LightDeflection.PulseSource.weightEq
#print axioms LightDeflection.PulseSource.positiveMass
#print axioms LightDeflection.PulseSource.bracket
#print axioms LightDeflection.PulseSource.inwardWitness

#print axioms LightDeflection.PulseBounds.symmetric
#print axioms LightDeflection.PulseBounds.reflected
#print axioms LightDeflection.PulseBounds.reciprocity
#print axioms LightDeflection.PulseBounds.equation
#print axioms LightDeflection.PulseBounds.distance
#print axioms LightDeflection.PulseBounds.depthCap
#print axioms LightDeflection.PulseBounds.projectBound
#print axioms LightDeflection.PulseBounds.curvature
#print axioms LightDeflection.PulseBounds.other
#print axioms LightDeflection.PulseBounds.diagonal
#print axioms LightDeflection.PulseBounds.formula
#print axioms LightDeflection.PulseBounds.positive
#print axioms LightDeflection.PulseBounds.monotone
#print axioms LightDeflection.PulseBounds.contracts
#print axioms LightDeflection.PulseBounds.stepBound
#print axioms LightDeflection.PulseBounds.inverseBound
#print axioms LightDeflection.PulseBounds.sizeNonneg
#print axioms LightDeflection.PulseBounds.initial
#print axioms LightDeflection.PulseBounds.fixedPoint
#print axioms LightDeflection.PulseBounds.error
#print axioms LightDeflection.PulseBounds.scaleBounds
#print axioms LightDeflection.PulseBounds.combine
#print axioms LightDeflection.PulseBounds.certificate
#print axioms LightDeflection.PulseBounds.enclosed
#print axioms LightDeflection.PulseBounds.shrinks
#print axioms LightDeflection.PulseBounds.positiveIff
#print axioms LightDeflection.PulseBounds.negativeIff
#print axioms LightDeflection.PulseBounds.nullIff
#print axioms LightDeflection.PulseBounds.direction
#print axioms LightDeflection.PulseBounds.relative
#print axioms LightDeflection.PulseGradient.undo
#print axioms LightDeflection.PulseGradient.axis
#print axioms LightDeflection.PulseGradient.height
#print axioms LightDeflection.PulseGradient.signDepth
#print axioms LightDeflection.PulseGradient.signSide
#print axioms LightDeflection.PulseGradient.neighborDepth
#print axioms LightDeflection.PulseGradient.differenceLaw
#print axioms LightDeflection.PulseGradient.neighborMin
#print axioms LightDeflection.PulseGradient.quadrant
#print axioms LightDeflection.PulseGradient.upstream
#print axioms LightDeflection.PulseGradient.order
#print axioms LightDeflection.PulseGradient.factor
#print axioms LightDeflection.PulseGradient.localSignal
#print axioms LightDeflection.PulseGradient.signalBounds
#print axioms LightDeflection.PulseGradient.signedFar
#print axioms LightDeflection.PulseGradient.inwardPart
#print axioms LightDeflection.PulseGradient.actual
#print axioms LightDeflection.PulseGradient.baseRange
#print axioms LightDeflection.PulseGradient.netRange
#print axioms LightDeflection.PulseGradient.remaining

#print axioms LightDeflection.PulseFlyby.energyEq
#print axioms LightDeflection.PulseFlyby.derivative
#print axioms LightDeflection.PulseFlyby.measuredSample
#print axioms LightDeflection.PulseFlyby.projectSub
#print axioms LightDeflection.PulseFlyby.drift
#print axioms LightDeflection.PulseFlyby.integrate
#print axioms LightDeflection.PulseFlyby.direct
#print axioms LightDeflection.PulseFlyby.skip
#print axioms LightDeflection.PulseFlyby.bypass
#print axioms LightDeflection.PulseFlyby.threeUpdates
#print axioms LightDeflection.PulseFlyby.locked
#print axioms LightDeflection.PulseFlyby.nativeMoment
#print axioms LightDeflection.PulseFlyby.tandemFields
#print axioms LightDeflection.PulseFlyby.fieldLaw
#print axioms LightDeflection.PulseFlyby.shiftEq
#print axioms LightDeflection.PulseFlyby.changeEq
#print axioms LightDeflection.PulseFlyby.full
#print axioms LightDeflection.PulseFlyby.removeDrift
#print axioms LightDeflection.PulseFlyby.stable
#print axioms LightDeflection.PulseFlyby.available
#print axioms LightDeflection.PulseFlyby.complete
#print axioms LightDeflection.PulseFlyby.tailBound
#print axioms LightDeflection.PulseFlyby.wholeError
#print axioms LightDeflection.PulseFlyby.normalization
#print axioms LightDeflection.PulseFlyby.transfer
#print axioms LightDeflection.PulseFlyby.mixedBound
#print axioms LightDeflection.PulseFlyby.mixedLimit
#print axioms LightDeflection.PulseFlyby.ready
#print axioms LightDeflection.PulseFlyby.noLeak
#print axioms LightDeflection.PulseFlyby.wholePulse
#print axioms LightDeflection.PulseFlyby.closeTail
#print axioms LightDeflection.PulseFlyby.inward
#print axioms LightDeflection.PulseFlyby.physical
#print axioms LightDeflection.PulseFlyby.remainderEq
#print axioms LightDeflection.PulseFlyby.sampleReady
#print axioms LightDeflection.PulseFlyby.weightedError

#print axioms LightDeflection.PulseBalance.chart
#print axioms LightDeflection.PulseBalance.newtonSlope
#print axioms LightDeflection.PulseBalance.integral
#print axioms LightDeflection.PulseBalance.opticalSum
#print axioms LightDeflection.PulseBalance.forwardSum
#print axioms LightDeflection.PulseBalance.diag
#print axioms LightDeflection.PulseBalance.remove
#print axioms LightDeflection.PulseBalance.combined
#print axioms LightDeflection.PulseBalance.compress
#print axioms LightDeflection.PulseBalance.group
#print axioms LightDeflection.PulseBalance.bound
#print axioms LightDeflection.PulseBalance.targetEq
#print axioms LightDeflection.PulseBalance.calibrated
#print axioms LightDeflection.PulseBalance.forceForm
#print axioms LightDeflection.PulseBalance.tilt
#print axioms LightDeflection.PulseBalance.signedInterval
#print axioms LightDeflection.PulseBalance.inward
#print axioms LightDeflection.PulseBalance.closure
#print axioms LightDeflection.PulseBalance.four
#print axioms LightDeflection.PulseBalance.zeroClock
#print axioms LightDeflection.PulseBalance.rest
#print axioms LightDeflection.PulseBalance.clockSlope
#print axioms LightDeflection.PulseBalance.clockUnits
#print axioms LightDeflection.PulseBalance.newtonTarget
#print axioms LightDeflection.PulseBalance.errorRatio
#print axioms LightDeflection.PulseBalance.stationaryZero
#print axioms LightDeflection.PulseBalance.signFromRest
#print axioms LightDeflection.PulseBalance.endpointTarget

#print axioms LightDeflection.PulseDistance.R.add
#print axioms LightDeflection.PulseDistance.R.sub
#print axioms LightDeflection.PulseDistance.R.scale
#print axioms LightDeflection.PulseDistance.R.neg
#print axioms LightDeflection.PulseDistance.R.div
#print axioms LightDeflection.PulseDistance.R.sum
#print axioms LightDeflection.PulseDistance.R.zero
#print axioms LightDeflection.PulseDistance.R.cx
#print axioms LightDeflection.PulseDistance.C.add
#print axioms LightDeflection.PulseDistance.C.sub
#print axioms LightDeflection.PulseDistance.C.scale
#print axioms LightDeflection.PulseDistance.C.right
#print axioms LightDeflection.PulseDistance.C.neg
#print axioms LightDeflection.PulseDistance.C.div
#print axioms LightDeflection.PulseDistance.C.conj
#print axioms LightDeflection.PulseDistance.C.dot
#print axioms LightDeflection.PulseDistance.C.sum
#print axioms LightDeflection.PulseDistance.C.zero
#print axioms LightDeflection.PulseDistance.entry
#print axioms LightDeflection.PulseDistance.start
#print axioms LightDeflection.PulseDistance.densitySum
#print axioms LightDeflection.PulseDistance.exteriorSum
#print axioms LightDeflection.PulseDistance.adjFirst
#print axioms LightDeflection.PulseDistance.adjLast
#print axioms LightDeflection.PulseDistance.lapSum
#print axioms LightDeflection.PulseDistance.stepSum
#print axioms LightDeflection.PulseDistance.propagate
#print axioms LightDeflection.PulseDistance.data
#print axioms LightDeflection.PulseDistance.diagonalSum
#print axioms LightDeflection.PulseDistance.expand
#print axioms LightDeflection.PulseDistance.antisymmetric
#print axioms LightDeflection.PulseDistance.fold
#print axioms LightDeflection.PulseDistance.kernel
#print axioms LightDeflection.PulseDistance.positive
#print axioms LightDeflection.PulseDistance.radiusPos
#print axioms LightDeflection.PulseDistance.asymptotic
#print axioms LightDeflection.PulseDistance.geometry
#print axioms LightDeflection.PulseDistance.split
#print axioms LightDeflection.PulseDistance.reference
#print axioms LightDeflection.PulseDistance.distanceLaw
#print axioms LightDeflection.PulseDistance.tight
#print axioms LightDeflection.PulseDistance.vanishes
#print axioms LightDeflection.PulseDistance.transfer
#print axioms LightDeflection.PulseDistance.measured
#print axioms LightDeflection.PulseDistance.signedDistance
#print axioms LightDeflection.PulseDistance.sustained
#print axioms LightDeflection.PulseDistance.normSq
#print axioms LightDeflection.PulseDistance.radialArm
#print axioms LightDeflection.PulseDistance.widthBound
#print axioms LightDeflection.PulseDistance.narrow
#print axioms LightDeflection.PulseDistance.enclosure
#print axioms LightDeflection.PulseDistance.uniform
#print axioms LightDeflection.PulseArm.gapPos
#print axioms LightDeflection.PulseArm.sideRadius
#print axioms LightDeflection.PulseArm.move
#print axioms LightDeflection.PulseArm.shieldLaw
#print axioms LightDeflection.PulseArm.crossing
#print axioms LightDeflection.PulseArm.near
#print axioms LightDeflection.PulseArm.coarse
#print axioms LightDeflection.PulseArm.finite
#print axioms LightDeflection.PulseArm.edge
#print axioms LightDeflection.PulseArm.comparison
#print axioms LightDeflection.PulseArm.gradient
#print axioms LightDeflection.PulseArm.sharp
#print axioms LightDeflection.PulseArm.fractionRange
#print axioms LightDeflection.PulseArm.estimate
#print axioms LightDeflection.PulseArm.weighted
#print axioms LightDeflection.PulseArm.fullWidth
#print axioms LightDeflection.PulseArm.vanishing
#print axioms LightDeflection.PulseArm.undoReflect
#print axioms LightDeflection.PulseArm.evenG
#print axioms LightDeflection.PulseArm.evenGain
#print axioms LightDeflection.PulseArm.retained
#print axioms LightDeflection.PulseArm.exchange
#print axioms LightDeflection.PulseArm.response
#print axioms LightDeflection.PulseArm.inwardBound
#print axioms LightDeflection.PulseArm.necessary
#print axioms LightDeflection.PulseArm.fourRequires
#print axioms LightDeflection.ModeIndex.materialBounds
#print axioms LightDeflection.ModeIndex.rotorBounds
#print axioms LightDeflection.ModeIndex.smallMix
#print axioms LightDeflection.ModeIndex.fastSign
#print axioms LightDeflection.ModeIndex.slowSign
#print axioms LightDeflection.ModeIndex.start
#print axioms LightDeflection.ModeIndex.rates
#print axioms LightDeflection.ModeIndex.baseRoot
#print axioms LightDeflection.ModeIndex.quadratic
#print axioms LightDeflection.ModeIndex.localBranch
#print axioms LightDeflection.ModeIndex.waveSlope
#print axioms LightDeflection.ModeIndex.phaseRate
#print axioms LightDeflection.ModeIndex.signs
#print axioms LightDeflection.ModeIndex.outside
#print axioms LightDeflection.ModeIndex.opposite
#print axioms LightDeflection.ModeIndex.stripRate
#print axioms LightDeflection.ModeIndex.splitStrip
#print axioms LightDeflection.ModeIndex.twoModes
#print axioms LightDeflection.ModeIndex.groupLaw
#print axioms LightDeflection.ModeIndex.atControl
#print axioms LightDeflection.ModeIndex.frequencyBranch
#print axioms LightDeflection.ModeIndex.groupAtSource
#print axioms LightDeflection.ModeIndex.link
#print axioms LightDeflection.ModeIndex.bondFactor
#print axioms LightDeflection.ModeIndex.relativeRate
#print axioms LightDeflection.ModeIndex.mismatch
#print axioms LightDeflection.ModeIndex.sameScale
#print axioms LightDeflection.ModeIndex.stripComparison
#print axioms LightDeflection.BranchID.original
#print axioms LightDeflection.BranchID.sizes
#print axioms LightDeflection.BranchID.masses
#print axioms LightDeflection.BranchID.clocks
#print axioms LightDeflection.BranchID.sep
#print axioms LightDeflection.BranchID.smooth
#print axioms LightDeflection.BranchID.existsBoth
#print axioms LightDeflection.BranchID.grow
#print axioms LightDeflection.BranchID.lowerUnique
#print axioms LightDeflection.BranchID.upperUnique
#print axioms LightDeflection.BranchID.lowSpec
#print axioms LightDeflection.BranchID.highSpec
#print axioms LightDeflection.BranchID.lowOnly
#print axioms LightDeflection.BranchID.highOnly
#print axioms LightDeflection.BranchID.continuousRoot
#print axioms LightDeflection.BranchID.tracks
#print axioms LightDeflection.BranchID.vectors
#print axioms LightDeflection.BranchID.vectorTracks
#print axioms LightDeflection.BranchID.endpoints
#print axioms LightDeflection.BranchID.vacuum
#print axioms LightDeflection.BranchID.populated
#print axioms LightDeflection.BranchID.transport
#print axioms LightDeflection.BranchID.selective
#print axioms LightDeflection.BranchID.waveRate
#print axioms LightDeflection.BranchID.integralRate
#print axioms LightDeflection.BranchID.angleRate
#print axioms LightDeflection.BranchID.reduction
#print axioms LightDeflection.BranchID.both
#print axioms LightDeflection.BranchID.fourTest
#print axioms LightDeflection.BranchID.comparison
#print axioms LightDeflection.TurnGradient.linear
#print axioms LightDeflection.TurnGradient.wallLaw
#print axioms LightDeflection.TurnGradient.interior
#print axioms LightDeflection.TurnGradient.shapeLaw
#print axioms LightDeflection.TurnGradient.smoothShape
#print axioms LightDeflection.TurnGradient.mirrorRange
#print axioms LightDeflection.TurnGradient.nearby
#print axioms LightDeflection.TurnGradient.farError
#print axioms LightDeflection.TurnGradient.coarseError
#print axioms LightDeflection.TurnGradient.localShape
#print axioms LightDeflection.TurnGradient.thin
#print axioms LightDeflection.TurnGradient.uniformGradient
#print axioms LightDeflection.TurnGradient.mirrorLarge
#print axioms LightDeflection.TurnGradient.armBound
#print axioms LightDeflection.TurnGradient.boundedError
#print axioms LightDeflection.TurnGradient.allSites
#print axioms LightDeflection.TurnGradient.wholePulse
#print axioms LightDeflection.TurnGradient.remainder
#print axioms LightDeflection.TurnGradient.angleLaw
#print axioms LightDeflection.TurnGradient.coefficientIff
#print axioms LightDeflection.DirectTurn.inj
#print axioms LightDeflection.DirectTurn.along
#print axioms LightDeflection.DirectTurn.across
#print axioms LightDeflection.DirectTurn.edge
#print axioms LightDeflection.DirectTurn.symmetry
#print axioms LightDeflection.DirectTurn.region
#print axioms LightDeflection.DirectTurn.lapMove
#print axioms LightDeflection.DirectTurn.step
#print axioms LightDeflection.DirectTurn.reference
#print axioms LightDeflection.DirectTurn.amp
#print axioms LightDeflection.DirectTurn.energy
#print axioms LightDeflection.DirectTurn.responseStep
#print axioms LightDeflection.DirectTurn.response
#print axioms LightDeflection.DirectTurn.field
#print axioms LightDeflection.DirectTurn.record
#print axioms LightDeflection.DirectTurn.positive
#print axioms LightDeflection.DirectTurn.aligned
#print axioms LightDeflection.DirectTurn.coeffMove
#print axioms LightDeflection.DirectTurn.responseMove
#print axioms LightDeflection.DirectTurn.direct
#print axioms LightDeflection.DirectTurn.finiteLimit
#print axioms LightDeflection.DirectTurn.reading
#print axioms LightDeflection.DirectTurn.valueLimit
#print axioms LightDeflection.DirectTurn.sameImpact
#print axioms LightDeflection.DirectTurn.sameReadingZero
#print axioms LightDeflection.DirectTurn.remote
#print axioms LightDeflection.DirectTurn.radial
#print axioms LightDeflection.DirectTurn.contrastLimit
#print axioms LightDeflection.DirectTurn.accumulated
#print axioms LightDeflection.PopulatedFlight.evolves
#print axioms LightDeflection.PopulatedFlight.control
#print axioms LightDeflection.PopulatedFlight.native
#print axioms LightDeflection.PopulatedFlight.weakSourcePower
#print axioms LightDeflection.PopulatedFlight.lowPowerPositive
#print axioms LightDeflection.PopulatedFlight.phaseFactor
#print axioms LightDeflection.PopulatedFlight.localLimit
#print axioms LightDeflection.PopulatedFlight.carrierLimit
#print axioms LightDeflection.PopulatedFlight.detector
#print axioms LightDeflection.PopulatedFlight.passage
#print axioms LightDeflection.PopulatedFlight.speed
#print axioms LightDeflection.PopulatedFlight.freeShift
#print axioms LightDeflection.PopulatedFlight.exterior
#print axioms LightDeflection.PopulatedFlight.cutoff
#print axioms LightDeflection.PopulatedFlight.tallyRate
#print axioms LightDeflection.PopulatedFlight.directionRate
#print axioms LightDeflection.PopulatedFlight.turnRate
#print axioms LightDeflection.PopulatedFlight.stable
#print axioms LightDeflection.PopulatedFlight.geometry
#print axioms LightDeflection.PopulatedFlight.matched
#print axioms LightDeflection.ChannelPassage.separate
#print axioms LightDeflection.ChannelPassage.select
#print axioms LightDeflection.ChannelPassage.reconstruct
#print axioms LightDeflection.ChannelPassage.smooth
#print axioms LightDeflection.ChannelPassage.scale
#print axioms LightDeflection.ChannelPassage.response
#print axioms LightDeflection.ChannelPassage.forward
#print axioms LightDeflection.ChannelPassage.localFlow
#print axioms LightDeflection.ChannelPassage.weak
#print axioms LightDeflection.ChannelPassage.source
#print axioms LightDeflection.ChannelPassage.nonzeroPair
#print axioms LightDeflection.ChannelPassage.profilePair
#print axioms LightDeflection.ChannelPassage.goodOpen
#print axioms LightDeflection.ChannelPassage.goodLimit
#print axioms LightDeflection.ChannelPassage.sumGood
#print axioms LightDeflection.ChannelPassage.allUpdates
#print axioms LightDeflection.ChannelPassage.pairLimit
#print axioms LightDeflection.ChannelPassage.allTimes
#print axioms LightDeflection.ChannelPassage.weakTotal
#print axioms LightDeflection.ChannelPassage.sourceTotal
#print axioms LightDeflection.ChannelPassage.transmission
#print axioms LightDeflection.ChannelPassage.fraction
#print axioms LightDeflection.ChannelPassage.across
#print axioms LightDeflection.ChannelPassage.pickedRate
#print axioms LightDeflection.ChannelPassage.stepLaw
#print axioms LightDeflection.ChannelPassage.measureRate
#print axioms LightDeflection.ChannelPassage.centerRate
#print axioms LightDeflection.ChannelPassage.directionRate
#print axioms LightDeflection.ChannelPassage.turnRate
#print axioms LightDeflection.ChannelPassage.flyby
#print axioms LightDeflection.ReturnPassage.repeatShape
#print axioms LightDeflection.ReturnPassage.rephase
#print axioms LightDeflection.ReturnPassage.positiveCrest
#print axioms LightDeflection.ReturnPassage.noUniformClearance
#print axioms LightDeflection.ReturnPassage.atSample
#print axioms LightDeflection.ReturnPassage.late
#print axioms LightDeflection.ReturnPassage.continuousBand
#print axioms LightDeflection.ReturnPassage.envelopeTail
#print axioms LightDeflection.ReturnPassage.envelopeClears
#print axioms LightDeflection.ReturnPassage.tapCost
#print axioms LightDeflection.ReturnPassage.currentSum
#print axioms LightDeflection.ReturnPassage.summable
#print axioms LightDeflection.ReturnPassage.finish
#print axioms LightDeflection.ReturnPassage.omitted
#print axioms LightDeflection.ReturnPassage.split
#print axioms LightDeflection.ReturnPassage.ledger
#print axioms LightDeflection.ReturnPassage.survival
#print axioms LightDeflection.ReturnPassage.centerLimit
#print axioms LightDeflection.ReturnPassage.bearingLimit
#print axioms LightDeflection.ReturnPassage.afterReturns
#print axioms LightDeflection.ReturnPassage.gateError
#print axioms LightDeflection.ReturnPassage.escapeError
#print axioms LightDeflection.ReturnPassage.coneEnd
#print axioms LightDeflection.ReturnPassage.fixedLaunch
#print axioms LightDeflection.ReturnPassage.inward
#print axioms LightDeflection.SignedCoefficient.gradient
#print axioms LightDeflection.SignedCoefficient.cell
#print axioms LightDeflection.SignedCoefficient.stepPos
#print axioms LightDeflection.SignedCoefficient.decreasing
#print axioms LightDeflection.SignedCoefficient.abel
#print axioms LightDeflection.SignedCoefficient.weightSum
#print axioms LightDeflection.SignedCoefficient.bound
#print axioms LightDeflection.SignedCoefficient.exactBeam
#print axioms LightDeflection.SignedCoefficient.farArc
#print axioms LightDeflection.SignedCoefficient.slab
#print axioms LightDeflection.SignedCoefficient.accumulated
#print axioms LightDeflection.SignedCoefficient.four
#print axioms LightDeflection.SignedCoefficient.exclude
#print axioms LightDeflection.SignedCoefficient.necessary
#print axioms LightDeflection.SignedCoefficient.fixedProbe
#print axioms LightDeflection.BackgroundScale.actual
#print axioms LightDeflection.BackgroundScale.native
#print axioms LightDeflection.BackgroundScale.force
#print axioms LightDeflection.BackgroundScale.shiftLaw
#print axioms LightDeflection.BackgroundScale.survives
#print axioms LightDeflection.BackgroundScale.commonUnits
#print axioms LightDeflection.BackgroundScale.coeval
#print axioms LightDeflection.BackgroundScale.matchedReadout
#print axioms LightDeflection.BackgroundScale.drift
#print axioms LightDeflection.BackgroundScale.velocityLaw
#print axioms LightDeflection.BackgroundScale.window
#print axioms LightDeflection.BackgroundScale.fixed
#print axioms LightDeflection.BackgroundScale.growth
#print axioms LightDeflection.BackgroundScale.transverse
#print axioms LightDeflection.BackgroundScale.extraLaw
#print axioms LightDeflection.BackgroundScale.mixedWave
#print axioms LightDeflection.BackgroundScale.scaleFixed
#print axioms LightDeflection.BackgroundScale.ratioLaw
#print axioms LightDeflection.BackgroundScale.noExpansionBias
#print axioms LightDeflection.BackgroundScale.unchanged
#print axioms LightDeflection.BackgroundScale.reverse
#print axioms LightDeflection.BackgroundScale.zeroMean
#print axioms LightDeflection.BackgroundScale.rulerLimit
#print axioms LightDeflection.MatchedResponse.normal
#print axioms LightDeflection.MatchedResponse.optimal
#print axioms LightDeflection.MatchedResponse.leastCost
#print axioms LightDeflection.MatchedResponse.gradient
#print axioms LightDeflection.MatchedResponse.errorBound
#print axioms LightDeflection.MatchedResponse.residual
#print axioms LightDeflection.MatchedResponse.bond
#print axioms LightDeflection.MatchedResponse.remainder
#print axioms LightDeflection.MatchedResponse.endpoint
#print axioms LightDeflection.MatchedResponse.matter
#print axioms LightDeflection.MatchedResponse.fullCalibration
#print axioms LightDeflection.MatchedResponse.existsWindow
#print axioms LightDeflection.MatchedResponse.light
#print axioms LightDeflection.MatchedResponse.Reading.calibration
#print axioms LightDeflection.MatchedResponse.Reading.deflection
#print axioms LightDeflection.MatchedResponse.Reading.gap
#print axioms LightDeflection.MatchedResponse.Reading.coefficient
#print axioms LightDeflection.MatchedResponse.Reading.excludes
#print axioms LightDeflection.BondCancellation.splitKick
#print axioms LightDeflection.BondCancellation.cancel
#print axioms LightDeflection.BondCancellation.step
#print axioms LightDeflection.BondCancellation.one
#print axioms LightDeflection.BondCancellation.prefixLaw
#print axioms LightDeflection.BondCancellation.advanceSum
#print axioms LightDeflection.BondCancellation.record
#print axioms LightDeflection.BondCancellation.planeLaw
#print axioms LightDeflection.BondCancellation.receiver
#print axioms LightDeflection.BondCancellation.lightLaw
#print axioms LightDeflection.BondCancellation.bodyLaw
#print axioms LightDeflection.BondCancellation.identity
#print axioms LightDeflection.BondCancellation.dark
#print axioms LightDeflection.BondCancellation.nonzeroBoundary
#print axioms LightDeflection.BondCancellation.terminal
#print axioms LightDeflection.BondCancellation.timeMoment
#print axioms LightDeflection.BondCancellation.pairZero
#print axioms LightDeflection.BondCancellation.squareZero
#print axioms LightDeflection.BondCancellation.finalZero
#print axioms LightDeflection.BondCancellation.clearedReceiver
#print axioms LightDeflection.BondCancellation.clearedGap
