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
  let expected : List String := ["LightDeflection.GlobalImpulse", "LightDeflection.Flight", "LightDeflection.FlightBalance", "LightDeflection.FlightCenter", "LightDeflection.NativeFalloff", "LightDeflection.FlightAngle", "LightDeflection.FlightReturn", "LightDeflection.CarrierEnergy", "LightDeflection", "LightDeflection.Bounds", "LightDeflection.Bundle", "LightDeflection.Controls", "LightDeflection.Flux", "LightDeflection.Optics", "LightDeflection.Phase", "LightDeflection.Point", "LightDeflection.Response",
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
    "LightDeflection.WeakPassage"]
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

-- LeanPool #1506 finite-flight extension and shared reflection lemmas.
#print axioms LightDeflection.Dynamic.Flyby.complete
#print axioms LightDeflection.Dynamic.Flyby.Carrier.balance
#print axioms LightDeflection.Dynamic.Flyby.armFlip
#print axioms LightDeflection.Dynamic.Flyby.litReflection
#print axioms LightDeflection.Dynamic.Flyby.blankReflection
#print axioms LightDeflection.Dynamic.Flyby.reflectedApertureZero
#print axioms LightDeflection.Dynamic.Flyby.momentZero
#print axioms LightDeflection.Dynamic.Flyby.directionZero

-- Historical research recovery: full causal-support projected impulse.
#print axioms LightDeflection.Dynamic.Flyby.GlobalImpulse.noSpringImpulse
#print axioms LightDeflection.Dynamic.Flyby.GlobalImpulse.transferLaw
#print axioms LightDeflection.Dynamic.Flyby.GlobalImpulse.globalImpulse
