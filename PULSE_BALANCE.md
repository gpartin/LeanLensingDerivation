# Comparing the complete light record with Newton's release

20 December 2026 · [Lean source](LightDeflection/PulseBalance.lean)

**What changed.** We can compare the two observations using the same fixed release without differentiating the clock. We can also estimate the difference using the signed light response before bounding it. The sign of the late velocity response and the size of the remaining light term are still open.

## What the matter measurement needs

Imagine a probe that moves inward, stops and remains there. Its average position is inward. A later reading of acceleration would be zero. To distinguish the two, compare velocities at the ends of the window.

For the unpushed pair let j be the inner site, a the transverse amplitude, m the first velocity index and N the positive number of updates. X is the full excess-charge center in Newton's diagonal-link chart. The Lensing chart counts two labels per link. The existing [centerScale](LightDeflection/ReleaseScale.lean) gives that conversion on every layer. The launch at zero drive in [Passage.record](LightDeflection/PassageRules.lean) uses the same fields as Newton's two-site trial. The statements here use the provider definitions already in Lensing. Newton's companion imports Lensing, so there is no reverse dependency.

Write s for native source strength, H = (1/19)² and S(k) for [PairReflection.stationary](LightDeflection/PairReflection.lean), the source derivative of the full-chart current. Reflection makes the source-free increment vanish at **every** k. The theorem `rest` establishes

    X(k+1,0) − X(k,0) = 0
    ∂ₛ [X(k+1,s) − X(k,s)] at zero = H S(k)/2.

Let u and v be the initial and final local tick lengths, T the elapsed time between velocity readings, and subscript 0 denote their actual control values. For clocks continuous and positive at zero, `clockSlope` proves the exact derivative of the average acceleration in Newton's link chart.

    ∂ₛ ā = H/(2T₀) × [S(m+N)/v₀ − S(m)/u₀]

Changes in the tick lengths multiply zero control increments. The control values themselves remain. With m = 0, `stationaryZero` and `signFromRest` show the average acceleration response is inward exactly when S(N) > 0. This concerns an average from rest. It does not assert acceleration is positive on every update. For m > 0 both readings matter.

When the control tick lengths equal 1/19 and T₀ = N/19, `clockUnits` gives the rate after the factor of two. For general clocks use the formula above. Their late calibration has not been inferred from the first two ticks. `endpointTarget` proves the exact matter expression for the unpushed record in its own native units.

    A = (lateral(j)+1)² × [S(m+N) − S(m)]/N × (legTime / rate)²

The new Newton finite-window confinement result allows its amplitude threshold to depend on the window and source. A fixed preparation through the physical limits still needs separate justification. No choice of amplitude based on the desired deflection is allowed.

## One signed light comparison

Each lattice site carries the same v40.5 complex χ and Ψ fields. The measured quantities are derived from those fields. The comparison leaves both launches and all updates intact.

Let B be the impact label. For each of the [four detector planes](PULSE_FLYBY.md), retain its signed control energy E, including returns. P is incoming slope minus outgoing slope. For a directed bond write I(t) = 1 when it crosses plane t in the orientation of the reading, and 0 otherwise. Choose a comparison profile z with P(z) = A. The canonical choice `target` puts the entire subtraction at the fourth detector. It changes no field.

    α = B × transverse offset × P(I/E)
    β = P(z I/E)
    corrected tangent = α × odd field response − (β/2) × control wave

This is an algebraic subtraction inside the detector. The half comes from differentiating squared amplitudes. `remove` proves the corrected link gives α times the original moment response before the offset weight, minus β times the signed energy. `forceForm` expresses that link through the [native force sum](LightDeflection/Accumulated.lean). No small-angle trajectory or guessed late-time sign is inserted.

Sum both time diagonals, all times and all neighbors into a signed contribution rᵢ at each site. `calibrated` gives ∑ rᵢ = beam − A. A common tilt and independent constant offsets on the two spans disappear from this sum. Let Uᵢ be the nonnegative control size from the squared link differences. `compress` proves that zero Uᵢ forces zero rᵢ.

    price = (∑ Uᵢ) × ∑ (rᵢ² / Uᵢ)      with zero contribution if Uᵢ = 0
    |beam − A|² ≤ price

This estimate retains cancellation within each site. `bound` proves it never exceeds the corresponding uncompressed estimate. Cancellation across sites can still make the true error smaller. For aligned smooth readings and A > 0, `errorRatio` proves

    |optical / material − 4| ≤ 4 √price / A.

The four on the right reflects the unit conversion. It is not evidence for a physical value by itself.

## Decision still required

`closure` gives the coefficient 4(1 + δ/A∞) if the average tends to A∞ > 0 and the signed mismatch tends to δ. `four` gives a sufficient test using a vanishing price. The direct signed sum remains valid even if that stronger estimate fails. Neither limiting estimate has been established for the actual populated family. Prove them with the measured clock and ruler, the same source scale, an identifiable escaping signal and the physical order of limits. No exchange of limits or uniformity in a weakening probe is assumed.

Local Lensing base 284352eb7b57443b422104886e9e9c8839aa8028 plus working sources. Newton base 67c9bc4b4597ee916459d38b4c2ce861e90a985e plus local companion sources inspected. Local C19 discovery used 24 checkouts and the cached public snapshot. No live public refresh, simulation, new dependency.
