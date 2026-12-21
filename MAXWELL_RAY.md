# What does the Maxwell-connected ray do at the point lens?

[Lean proof](Checks/MaxwellRay.lean) · [Maxwell branch](BRANCH_ID.md) · [Local symbol and link rotation](MODE_INDEX.md)

**The weak single-mode ray at the reference pitch turns outward.** With inward positive and source strength set by the measured fractional χ clock reduction, its coefficient is strictly negative. This excludes +4 for this optical approximation. The direction of the complete outgoing Maxwell pulse remains open.

[OpticalValue.interval and measured](Checks/OpticalValue.lean#L118) give a strict enclosure in these units.

    −1.65 < C_in < −1.44

The interval bounds the coefficient mathematically. Its width comes from rational bounds on the rotating phase, polarization, stiffness, force and link contribution. The result uses the unique continuous Maxwell branch and the existing aligned observer measurement for every solution of the ray equation. The sign is opposite to the inward benchmark. A positive change of units preserves that sign.

## Which wave and which distances?

Follow the lower rotating-frequency root at spatial phase π/3 per depth label, with centered step 1/19. BranchID.vacuum, tracks and populated connect it continuously to the transverse χ Maxwell phase at zero population. This continuation labels the mode. It does not show that a pulse entering the populated region stays entirely in it. The two roots of the older principal-speed calculation use a different approximation. Their quoted coefficients do not apply here.

Use orthogonal depth and lateral diagonals of equal far-field length. Use the same units for the incoming miss distance b, longitudinal position z and clock strength μ. The first-order fractional slowdown is D = μ/√(b²+z²). The theorem calibrated takes the point-source limit for the clock and local wavenumber at fixed separation. A lattice label alone does not measure distance. Common far-field units cancel in b/μ. First-order changes to the two receiver scales multiply zero unperturbed tilt and leave its derivative unchanged. This uses normalized differentiable rulers. It does not construct a ranging signal.

## How the wave changes direction

One part of the transverse force propagates χ alone. The other acts on a combination of χ and Ψ. At neighboring sites the Ψ oscillations drift in phase. This affects only the second part. The drift accumulates over the elapsed time, so dropping it solely because the source is weak is unsafe.

Let y be the selected frequency, ρ the Ψ-to-χ mode amplitude ratio, v its positive forward group velocity, and S = 1 + (Ψ₀ − χ₀ρ)²/361 the projected stiffness. Here the subscript 0 denotes populated background amplitudes. The fraction of S from the area term is (S−1)/S. Write f for ClockBend.factor, g = f(S−1)/S and I = χref × ModeIndex.indexRate(y).

In the local plane-wave approximation the relative rotation shifts the area wavenumber by −f n ∂zD at update time n. The bare χ contribution sees no such shift. The proof uses the actual two-field matrix coefficients, their rotation and the centered C19 symbol. The step from exact link differences to a smooth gradient is a geometric-optics approximation. No uniform error bound for the full lattice evolution is assumed or proved.

For the first-order phase correction φ on the unperturbed path, the ray equation reads

    ∂zφ + (1/v) ∂nφ = I D + g n ∂zD.

Subtract g n D from φ. Differentiating n along the ray contributes 1/v. The resulting phase accumulates at the rate

    (I − g/v) D.

At the receiver the link shift cancels the transverse derivative of the subtracted endpoint term. The −g/v inside the path integral remains. It reinforces the outward sign because I < 0, g ≥ 0 and v > 0.

The C19 dispersion surface converts transverse phase slope into group direction. At the reference pitch its transverse curvature divided by the longitudinal slope is K = 32 (1/19)² / slopeK > 0. Integrating from −L to +L and taking L to infinity gives

    C_in = 2 K (I − g/v) < 0.

The proof constructs a solution, determines its phase uniquely for positive b, and proves the same limit for every solution of this ray equation. The coefficient is independent of b at this order. The number four enters only in the final comparison.

## Which mode can give four at this pitch?

[ModeTarget](Checks/ModeTarget.lean) works backward from the same optical formula. At π/3 the geometric multiplier K is 8/(5√3). Thus +4 requires I − g/v = 5√3/4. The Maxwell-connected root has negative I and nonnegative g/v. The other root gives 28 < C_in < 32. The two roots exhaust the principal interval [0,π] of the specified transverse determinant at this pitch. Neither gives four.

For a fixed incoherent average with higher-mode fraction p, the unique fraction that would yield four is

    p = (4 − C_low)/(C_high − C_low),    0.16 < p < 0.191.

The prepared uniform forward currents give p < 1/801 on both positive depth increments. The necessary share is more than 128 times that fraction. This comparison concerns the two current weights before scattering. The algebra does not establish those weights at an outgoing detector. Choosing p from the desired answer would fit the coefficient.

## Wavelength and the sign of the turn

[PitchScan](Checks/PitchScan.lean) varies the spatial pitch k on the same depth diagonal while keeping the populated background, its gravitational response and the clock convention fixed. A period equals 2π/k in depth-label increments. A depth increment is a phase coordinate, not an inhabitant's unit of length.

The low rotating-frequency root is unique below π/2 and continuous in k on every closed interval from positive pitch to π. At k = π/3 it agrees with the [Maxwell continuation](Checks/ClockFrequency.lean) and reproduces the previous coefficient. This extends the mode by continuity along the populated dispersion curve. It does not assign the incident pulse to that mode at a different pitch.

### Why a match exists

Let F be the slope of the spatial symbol along the path and T its curvature transverse to the path. Differentiating the existing C19 symbol gives

    F = dt² (32 sin k + 8 sin 2k)
    T = dt² (32 cos k + 16)
    C = 2 T N / (F² S)

Here dt = 1/19, S is the positive projected stiffness, and N is the signed material and link contribution in the numerator of the ray response. Theorems onShell and transport give the projected two-field equation and its first variation. Theorem integrated uses the existing weak point-profile angle integral. The local plane-wave and slowly varying gradient assumptions are the same as above.

The sign of N stays negative. The sign of T changes at 2π/3. At longer periods the ray bends outward. At exactly three depth increments the linear transverse curvature vanishes. At shorter periods the ray bends inward. At π the longitudinal slope vanishes, so the endpoint is excluded as a propagating measurement.

For any positive target c, the continuous expression 2 T N − c F² S is negative at 2π/3 and positive at π. Consequently a pitch strictly between those endpoints gives C = c with positive forward slope. Theorems anyPositive and shortMatch establish this without sampling wavelengths. Four is one such value. The model needs an independent physical reason to select a particular pitch before the match can be called a prediction.

### What the other inputs allow

* The free radial equation fixes the zero-source population at the specified χ radius and rotation load. Theorem fixedPopulation specializes Gravity's population_iff. A different background would need its own self-consistent clock and lens response.
* The two-current calculation at π/3 gives the required share above. Interference and changes of mode during propagation lie outside that fixed average. The actual outgoing fraction is undetermined.
* A positive rescaling of the source leaves the long-period sign negative. Converting a fractional clock dent to GM/c² would need independent justification.

The proof concerns the first-order optical approximation on the chosen diagonal. It does not establish a universal lensing coefficient, a broadband pulse response or the accuracy of a local ray approximation near the edge of the dispersion band.

## Does a long wavelength select four?

[OpticalLimit.lean](Checks/OpticalLimit.lean) takes the weak-source derivative at each fixed pitch, integrates to distant receivers as in PitchScan.integrated, then lets k approach zero from above. The spatial period in depth labels is 2π/k. The background and time step stay fixed.

The longitudinal slope F vanishes linearly with k. The direct field term in N vanishes quadratically, so its contribution after division by F² stays finite. The relative clock rotation leaves a nonzero term in N. Dividing this term by F² makes the response grow with the square of the period.

    F/k → 48 dt²
    C_material → −χref δA/A
    k² C → −4 f (A − 1) Im(α) / (48 dt² A²) < 0

Here A is the limiting stiffness, δA its material variation in ModeIndex, α the reference χ rotor and f the clock rotation factor. The leading 4 in this expression multiplies background-dependent quantities. The full coefficient tends toward negative infinity.

Theorems scaled, outwardLimit and noFiniteTarget exclude every finite long-period limit for this branch in the fractional-clock normalization. A short-period match still exists. The divergent derivative does not imply an infinite physical angle at fixed source strength. The approximation has no uniform error estimate in this limit.


## What is still open?

The approximation keeps one polarization branch, a slowly varying local plane wave, a weak static clock profile and a first-order ray direction. It omits mode conversion, interference, reflections and broadband readout. It does not show that the same branch controls the measured four-receiver signal. No result here identifies the clock normalization independently with GM/c².

## Provenance

Working tree based on LeanLensingDerivation 284352eb7b57443b422104886e9e9c8839aa8028. Uses the existing pins for Maxwell 8ba1c40fa36fa88d01a8c658680f2f33d920c64f, Metric baecb6ed73140d018e817291b609d29e85c48594, Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d and C19Core 256162ba4119650411258c4776638458ad21a481. Discovery used local checkouts and cached public results. No public refresh, new dependency or simulation.
