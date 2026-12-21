# A light packet prepared in the populated background

20 December 2026 · Paper 45 v40.5 · V3.7 · [Lean module](LightDeflection/PopulatedFlight.lean)

**A moving peak survives the weak dent on a finite schedule of receivers. The direction of net energy transfer is still open.** This is a separate launch for the populated pulse. The older tandem launch and its results are unchanged.

## What changes in this experiment

[Branch identification](BRANCH_ID.md) connects the lower rotating frequency at pitch π/3 to vacuum Maxwell light along a particular family of uniform backgrounds. We use that choice before measuring any angle. [LowTrain](LightDeflection/LowTrain.lean) supplies the two transverse components of the coupled packet in χ and Ψ. The tangent solution sets the first two frames. The subsequent evolution uses the full nonlinear action update.

[run and control](LightDeflection/PopulatedFlight.lean#L20) use the same finite transverse seed in both runs. Every site, including the launch region, starts with the axial seeds from the point history at its translated coordinate. At strength σ the radial seed is χref − σ G, with G the existing lattice Green function with a 1/r tail. The population and phase follow the same source. At zero strength this is exactly the existing uniform populated shot. There is no vacuum wall or imposed path. The finite mask truncates only the incident preparation. Its edges can still matter to an integrated measurement.

[exterior and cutoff](LightDeflection/PopulatedFlight.lean#L253) use the freely evolving Stage 2 history, available near σ = 0 by point_histories. Beyond the finite reach of the pulse the complete state equals the translated point history. The signed carrier current accumulated over N updates vanishes outside reach F (N+1). The aperture for that sum therefore includes all contributing bonds, including return crossings.

## What the receivers establish

[passage and speed](LightDeflection/PopulatedFlight.lean#L177) use the existing transverse χ carrier energy, including the neighbor links. Let y be the selected frequency, P the derivative of its inverse pitch function at y, z a station depth relative to the launch, and a the pulse amplitude. With sinc(x) = sin(x)/x and sinc(0) = 1, the normalized local energy approaches

    E(z,t) / a²  →  lowPower(y) × sinc²((P z − t)/2).

The gain is strictly positive. At t = P z the reading exceeds half this gain and beats every other time on the chosen finite schedule, provided it contains the expected arrival. For two stations the ratio of lattice depth difference to sample time difference tends to 1/P > 0. This is a depth per update. A physical ruler and clock are still needed.

[matched](LightDeflection/PopulatedFlight.lean#L389) places a single launch at global depth −6j, perpendicular coordinate zero, and lateral label 2b > 0. The four stations at relative depths 2j, 4j, 8j, 10j lie at global depths −4j, −2j, 2j, 4j. Both signs of source strength near zero and the control share the packet and schedule. The source does not move between those runs. The impact label b can be chosen independently of j.

The order matters. Choose sufficiently many tones m, then sufficiently fine sampling j, then sufficiently small positive a, then sufficiently small |σ|, including zero. The allowed source interval can shrink with the preceding choices. The patch covers the backward cones of the readings and may seed a nonzero tail at the receivers. This is a moving envelope, not a first-arrival or fixed-strength scattering theorem.

## How to measure bending

[native](LightDeflection/PopulatedFlight.lean#L44) differentiates both fields at fixed launch and amplitude. It reuses the Ψ density and rotor derivative and the complete coupled update. [turnRate](LightDeflection/PopulatedFlight.lean#L367) applies the existing signed flux derivative to this history.

For each plane let E be accumulated signed transfer and M its lateral first moment. For positive control transfers on all four planes, the center is M/E, its derivative is (M′E − ME′)/E², and each pair measures the arctangent of its center slope. Subtract the outgoing angle from the incoming angle, then subtract the same difference in the control. The derivative retains both denominator changes and the arctangent factor 1/(1+slope²). No symmetry of the finite mask is presumed. [stable](LightDeflection/PopulatedFlight.lean#L370) propagates strict control positivity to nearby source strengths if it holds.

**The next test is signed transfer on those same four planes.** A local energy peak alone cannot supply the positive net readings required by turnRate. Determine whether incident energy escapes after subtracting returns and controlling initial tails, mode conversion and the observation cutoff. Then decide the sign and impact scaling of the turn against the independently calibrated matter response. The existing tandem coefficients cannot be assigned to this preparation. Neither a CMB identification, a sustained inward turn nor a coefficient of four follows here.

## Reuse and verification

Discovery covered 24 local checkouts and 21 public repositories. The lensing working tree at 284352eb7b57443b422104886e9e9c8839aa8028 supplied BranchID, PulseFar, PulseInteractions, PulsePowerCheck, LowerArrival and their upstream results. The lower-mode energy argument adapts the higher-mode frame proof and reuses the frame, power, weak-pulse and localization lemmas. Existing provider revisions used through the project are C19Core 256162ba41, Metric baecb6ed73, Maxwell 8ba1c40fa3 and Gravity dc0c63d353. The unloaded Lorentz sector, distinct DarkMatter histories and conditional Newton calibration do not supply the missing signed reading. Dependencies are unchanged.

Run `python -X utf8 verify.py --old` for the module build and axiom audit, then `python -X utf8 check_pins.py`. No simulation.
