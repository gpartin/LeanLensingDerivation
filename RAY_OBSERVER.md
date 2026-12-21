# What an observer using χ clocks can infer

[Lean audit](Checks/RayObserver.lean) · [Ray model](MAXWELL_RAY.md) · [Reciprocal calibration](Checks/RadarMatch.lean)

## Finding

A difference in clock readings can mimic a difference in travel times. It cannot by itself establish a turn. In the specified single-mode calculation, the outgoing direction really does change relative to aligned reference axes. The first-order turn remains outward after the local clock and length conversions. The direction of the escaping broadband pulse is still unknown.

### Which side is faster?

For a positive impact parameter the source is on the side of smaller lateral coordinate. The two comparison sites have the same depth. In the local frozen symbol at the reference pitch, the more depressed clock is on the side where the Maxwell-connected branch has the larger first-order increase in rotating-frame phase speed. The other mode has the opposite ordering. These are derivatives at zero source strength. The word “faster” here refers to crests in the rotating coordinates. It does not give an arrival speed for energy. See `ordering` and `crest`.

### A timing trap in the actual equations

Compare two translated two-site launches at offsets r and r+1 with the same positive travel count L. For each fixed finite geometry and sufficiently small positive source strength the first nonzero disturbance reaches both target sites on update L. The nearer clock logs less elapsed time. Dividing the readings by the local χ clock ratios gives equal times. The proof uses the native histories, first-hit theorem and pre-arrival clocks. It makes no uniform claim about how weak a signal a detector can see as the travel count grows. These are separate matched launches. See `front` and `timingTrap`.

### What the observer calls distance

In a stationary local patch let N be the clock rate relative to the control, d the coordinate baseline, v the speed of the reciprocal calibration signal and u the speed being tested in those coordinates. With the calibration speed taken as one unit locally, half the round-trip clock reading is Nd/v. Dividing this length by Nd/u gives u/v. A faster common signal can yield a shorter measured baseline and exactly the same inferred speed. This identity alone gives no evidence for constant propagation speed. One-way timing also depends on clock synchronization. See `localReading`, `shorter`, `offset` and `matchedUnits`.

### What survives in the measured angle

Each endpoint uses its own χ clock. The two ranging speeds can have different first derivatives. The source-off lengths agree by the reciprocal first-contact proof. For any differentiable changes of these scales, the angle derivative of a straight control ray is unchanged since each scale variation multiplies zero unperturbed tilt. Inward-positive, the finite normalized reading is

    C_ray L / √(b²+L²) < 0

for b,L positive. Here b is the reference miss distance, L the half-length of the ray passage, and C_ray the previously derived single-branch coefficient. The limit is C_ray for every solution of the stated ray equation. This uses a common physical conversion for b and μ. See `finiteSign` and `measuredLimit`.

## Red-team boundaries

- **High concern for an observational claim.** Lengths and durations alone do not establish a common direction. Allow independent source-dependent changes in the orientation of the two instruments and the inferred slope can have either sign. This is an ambiguity of the readout, not a new force. A shared reference direction observed in the same configuration cancels the error exactly. The proof does not supply that reference physically. See `orientation`, `frameAmbiguity` and `relativeFrame`.
- **High concern for a full-pulse claim.** The single branch is selected by continuity from the Maxwell preparation. Mode conversion, interference and the detector's late-time response are not bounded by this calculation. The reciprocal pitch uses a first signal on the background, not a guarantee that the observed energy follows that signal. The inhomogeneous local reciprocal speed is an input to the measurement model.
- **No sign reversal from local scaling.** An apparent source position on the sky, a gradient of one-way arrival times, and the direction of energy propagation are different observables. In a simple front with a shared time standard and parallel axes, advancing the outer edge first tilts the normal inward. The conditional result above has the opposite ordering.

In general relativity observers locally measure the same vacuum light speed. Spatial geometry also enters when comparing directions over the full path. The [Einstein Online explanation](https://www.einstein-online.info/en/spotlight/equivalence_light/) explains why clock behavior alone is insufficient. See also [the observable deflection](https://www.einstein-online.info/en/Light_deflection/).

## Verification scope

Local lensing working tree based on 284352eb7b57443b422104886e9e9c8839aa8028. Imports Checks.MaxwellRay and Checks.RadarMatch with the existing Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, Metric baecb6ed73140d018e817291b609d29e85c48594 and Maxwell 8ba1c40fa36fa88d01a8c658680f2f33d920c64f pins. Local discovery and cached public leads only. No simulation, new dependency, change to the earlier proof.
