# LeanLensingDerivation · V1 proof guide

The question is whether a localized wave transfers energy toward a weak point source. On the C19 lattice we can prove the sign one update behind the leading edge. Following that sign for the entire pulse requires additional estimates.

## Five results in the LeanPool port

The namespace is `LightDeflection.Dynamic`. Each link opens the original proof.

1. [behindTip](LightDeflection/Downstream.lean). Prepare a finite patch with an isolated leading site at lateral offset at least two. For sufficiently weak positive sources the first site reads positive forward and zero sideways current in component 0. One update later the six slanted paths give net inward work. The early sign can also occur at zero phase step.
2. [allSitesTest](LightDeflection/AllSites.lean). For a fixed time horizon, cover the finite region reachable from the prepared patch. The sign of the accumulated sideways reading over that cover is determined exactly by a comparison of the adjusted endpoint change with the remaining work.
3. [noUniversalLimit](LightDeflection/NoLimit.lean). A period-three solution with zero χ has zero component-0 current but a nonconvergent accumulated change term. This tests the unrestricted equations. It does not describe the prepared Maxwell pulse.
4. [cannotReverseAlone](LightDeflection/WeakBound.lean). At each fixed cutoff and sufficiently small positive strength, the joint-change penalty is less than half the magnitude of the initial inward signal. A reversal would require a larger contribution from the one-factor terms. The allowed source strength may depend on the cutoff.
5. [weakPassage](LightDeflection/WeakPassage.lean). For the two-site launch, assume a uniform reference bound R, a uniform squared-response bound C s², and 2√(CR) strictly below the initial margin. For sufficiently small positive s the six-site cumulative reading stays negative from the second update and converges to a negative limit.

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
