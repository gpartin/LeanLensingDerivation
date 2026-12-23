# LeanLensingDerivation · V1 proof guide

The question is whether a localized wave transfers energy toward a weak point source. On the C19 lattice we can prove the sign one update behind the leading edge. Following that sign for the entire pulse requires additional estimates.

## Five results in the LeanPool port

The namespace is `LightDeflection.Dynamic`. Each link opens the original proof.

For the prepared launches in results 1, 4 and 5, the Maxwell carrier travels along (0, 1, 1). Its component-0 amplitude and component-2 bias are both nonzero and satisfy amp² + bias² = 361.

1. [behindTip](LightDeflection/Downstream.lean). Splice the finite patch through its leading site, the tip, at lateral offset at least two. Every other prepared site must lie at least two depth layers behind it. For a sufficiently weak positive point source, the first component-0 reading is forward with zero sideways current. One update later, the sum over all seven advancing links is forward and strictly inward. Its transverse component equals the contrast on the six-site detector. The early sign can also occur at zero phase step.
2. [allSitesTest](LightDeflection/AllSites.lean). For a fixed time horizon, cover the finite region reachable from the prepared patch. The sign of the accumulated sideways reading over that cover is determined exactly by a comparison of the adjusted endpoint change with the remaining work.
3. [noUniversalLimit](LightDeflection/NoLimit.lean). A period-three solution with zero χ has zero component-0 current but a nonconvergent accumulated change term. This tests the unrestricted equations. It does not describe the prepared Maxwell pulse.
4. [cannotReverseAlone](LightDeflection/WeakBound.lean). Prepare just the tip at lateral offset at least two and its C19 neighbor two depth layers behind it on the same diagonal. At each fixed cutoff and sufficiently small positive strength, the joint-change penalty is less than half the magnitude of the initial inward signal. A reversal would require a larger contribution from the one-factor terms. The allowed source strength may depend on the cutoff.
5. [weakPassage](LightDeflection/WeakPassage.lean). Use the same diagonal pair. At every cutoff, assume the zero-source reference total is bounded by R and the response penalty by C s² for all sufficiently small positive source strengths s. Divide the initial inward magnitude by s and take the limit as s approaches zero from above. This limit is the margin. If 2√(CR) is strictly below that margin, then for sufficiently small positive s the six-site cumulative reading stays negative from the second update and converges to a negative limit.

The estimates in the fifth item remain hypotheses. A far-field deflection angle for the actual pulse would also require control of forward transport. The [separate optical model](LENSING.md) is outside this port.

## Source map

The standalone project includes the optical analysis. The focused port groups the 81 modules reached by these five results into eight files, preserving theorem names and using the accepted LeanPool versions of the incident force, point source and Maxwell carrier. The original sources use the MIT license. G. D. Partin directed the research and AI assistants wrote the Lean proofs and the port.

| LeanPool file | Standalone modules in dependency order |
| --- | --- |
| LaunchData | Native, Crossing, Edge, Beam, Front, Hits, Packet, Mirror, GreenOrder, Tip |
| Energy | Work, Current, Meter, TipMeter, Routes, Variation, Coherence, LinkAlgebra, Head, WorkOrder |
| FirstTurn | Fan, Gate, Screen, Aperture, Complete, Inference, Six, Turn, Plane, Downstream |
| Balance | Margin, Carry, Echo, Flow, FieldBound, Pass, Certificate, Survival, Surface, Moment |
| Reflection | Polar, Calibration, Orientation, TwoPlanes, Matched, StraightPartner, Stored, Transient, TwoRelease, Clearance, Departure |
| FullSupport | Entire, Changing, ExitBalance, Delayed, FirstChange, PairedChanges, LoadCancellation, PumpMirror, Fading, PairLimit, Accumulation, Reduced, AllSites |
| FixedTime | ReturnOrbit, ReturnSum, NoLimit, WorkDifference, Quadratic, PacketBound, InteractionBound, NetBound, WeakBound |
| Persistence | Optimize, LimitBound, CrossCost, CrossSum, AllTimes, ReversalFloor, Sustained, WeakPassage |

## Finite-flight and carrier-energy extension

The selected extension contains seven proof modules (Flight, FlightBalance,
FlightCenter, NativeFalloff, FlightAngle, FlightReturn and CarrierEnergy).
`LightDeflection.Dynamic.Flyby.complete` proves that at a finite time cutoff
every detector aperture containing the reachable patch at N+1 gives the same weighted
plane sum of the time-integrated current over all components after subtracting
the matching empty-launch control. `LightDeflection.Dynamic.Flyby.Carrier.balance`
proves the exact local two-layer carrier energy balance: the change equals
local exchange plus the signed sum of bond flows. Carrier energy is nonnegative
and the flow reverses sign on a reversed bond. The vacuum carrier has zero
exchange. The two-plane angle and limiting results retain their explicit
passage and tail assumptions. The native early angle has a vanishing
impact-scaled linear response in its stated far-offset limit. These results
do not establish the final outgoing angle of an arbitrary physical pulse.

Review corrections from [LeanPool PR #1506](https://github.com/LeanPool/lean-pool/pull/1506),
specifically [511c7843](https://github.com/LeanPool/lean-pool/commit/511c7843727c615bb96a1968b2e204f1edd54e75),
reuse the existing arm reflection and factor the enlarged-aperture cancellation
into a shared lemma for net and sign-selected crossing sums. The root import retains
all earlier declarations.
