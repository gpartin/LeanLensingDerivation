# Stage 15 · Can matter calibrate the lens independently?

**First motion of matter-phase charge gives a measurable scale that depends on the release. The gravitational mass inferred from free fall of a stable body remains undetermined.** Neither of the two natural release scales converts the existing normal-entry optical example to 4.

This stage follows the research checkpoint, starting from `330cf96`. It uses Paper 45 v40.5, the same populated point-source family, the original centered step h = 1/19 and the same pinned libraries. No simulations, fitted branch weights or geodesic equations enter. The research tag stays fixed.

## What moves?

Imagine surrounding the source with a broad, faint disturbance of the matter field Ψ. Count how much conserved matter-phase charge is inside a closed surface. The disturbance starts with zero spatial current. After a single update, differences in the local oscillation produce an imbalance across the surface. We measure the change in that count, including the response of χ.

An inward transfer can occur without any compact object falling. Charge can move from one part of an extended wave to another. A collection of stable bodies and a broad field prepared to have zero initial flow need independent tests. In particular, the initial charge does not specify both time layers of the wave.

## 1. Discrete lattice and the independent probe

Let R = 7565233/500000 be the background χ amplitude and P the ambient squared Ψ amplitude, called `bath` in Gravity. The source parameter is s and Gᵢ is the existing C19 Green function. Away from the source, the exact rotating preparation gives

    rᵢ = R − s Gᵢ
    W(u) = 3(u − 361)⁵ / 19⁸
    pᵢ² = K − W(rᵢ²)
    Bᵢ = rᵢ² + pᵢ²
    dᵢ = Gᵢ/R.

Here K is the χ rotation load. Bᵢ is the Ψ restoring load. W denotes the radial load in this paragraph. The area field in the code is also named W and means χ ∧ Ψ. The term dᵢ is the derivative of the fractional clock reduction at zero strength. The calculation retains Gravity's source-site correction for the background. The harmonic simplification is used only on exterior crossing bonds.

Reuse [the source-density derivatives](LightDeflection/Coherence.lean), [the rotating background](LightDeflection/OccupiedLaunch.lean), and the native [position-Verlet update](LightDeflection/Native.lean). The probe adds a real transverse Ψ amplitude t on a finite patch covering both endpoint stencils of every boundary link. The two-layer datum for its earlier value is t times the conjugate of a complex multiplier d. All background components also evolve. Define

    H = h²,   M = R² + P,   X = R²/361
    g = R² (1 − W′(R²))
    C = 1 − H M/2,   U = 1 − C²,   S = √U
    cᵢ = 1 − H Bᵢ/2,   qᵢ = √(1 − cᵢ²).

The local matched multiplier is cᵢ + i qᵢ. The uniform multiplier is C + i S. Both follow the same ambient solution when the source is off. At positive strength they prescribe different previous layers. [MassScale](LightDeflection/MassScale.lean) proves cᵢ′(0) = H g dᵢ and qᵢ′(0) = −C H g dᵢ/S.

[MassRelease](LightDeflection/MassRelease.lean) derives the broad-patch update on the infinite lattice. Harmonicity eliminates the local spatial terms at release. The new transverse Ψ is t(2cᵢ − Ht² − conjugate(d)). The new axial χ is rᵢ(α − Ht²), where α is its ambient unit rotation. The probe acts back on χ even in this first step.

## 2. Internal measurement using matter charge

[MassCurrent](LightDeflection/MassCurrent.lean) uses LeanGauge's charge and directed matter flux directly. [MassContinuity](LightDeflection/MassContinuity.lean) proves the matching local continuity law on the infinite C19 lattice. The source-off charge deposit per plateau site is t² S/h. Normalize the second difference of enclosed charge by that deposit and h². For the tuned release the local deposit varies with strength. We hold the normalizer fixed at its source-off value.

Take the small-probe limit t → 0 first. Then differentiate in s at zero. [MassResponse](LightDeflection/MassResponse.lean) gives the directed response per unit bond weight

    J′ᵢⱼ = m (dⱼ − dᵢ)
    m_local = X H g / U          between 0.45636311 and 0.45636312
    m_uniform = 2 X H g          between 0.58819 and 0.58821.

No optical bending coefficient is used to calculate m. The comparison is between matter response and an independently measured clock profile. Each geometry is finite, with no restriction on the shape of the closed surface except that the origin and its first neighbors lie inside. Opposite orientations cancel in the interior. The Green identity fixes the sum on the boundary. [MassSurface](LightDeflection/MassSurface.lean) and [MassCalibration](LightDeflection/MassCalibration.lean) prove

    derivative of the normalized enclosed-charge change = 12 m/R
    derivative of Gravity's source energy at the origin = 12 D/R
    ratio of these responses = m/D,   D = R² + 3P/2.

This is an independent comparison with source energy in native units. The observer uses the matter-phase count and an ambient reference. The calculation does not identify that charge with mass in kilograms. The observable involves two successive updates after the supplied initial pair. Its first time difference is zero. Its second time difference measures the first nonzero redistribution.

## 3. Red-team controls and an independent dispersion check

**Equal charge is insufficient.** [MassControls](LightDeflection/MassControls.lean) varies only the real part of the previous multiplier to C + k(cᵢ − C), keeping its imaginary part S. The release layer, initial site charges, zero spatial current and source-off control all agree. The first outgoing flux is exactly (1 − k/2) times the uniform flux, even at finite probe amplitude on the exterior plateau. k = 2 cancels it and k = 4 reverses it. [releaseTest](LightDeflection/MassCalibration.lean) proves the same cancellation and reversal for the enclosed weak response. The earlier fields and energies need not agree. These are admissible Cauchy data, with no claim that they are stable particles or pure modes.

**Why the tuned value deserves a separate test.** [MassInertia](LightDeflection/MassInertia.lean) uses the coupled determinant from LeanMetric at the same background. At the isolated counter-rotating matter root, parameterize the spatial load T = h² times the C19 symbol by a change y of lab phase magnitude. With φ = arccos C, the relative phase is −2φ − y. The nearby exact determinant curve obeys T′(0) = 2S/X. The local rest-phase derivative is −H g dᵢ/S. Thus

    −[2 / T′(0)] × derivative of the local rest phase = m_local dᵢ.

The two calculations agree as numbers. The dispersion result concerns a homogeneous tangent branch. The tuned release uses a positive rotation and a finite patch. The calculation does not show that this patch populates the counter-rotating branch or that a localized body follows the inferred potential.

## 4. Far field and the comparison with 4

The scalar m dᵢ reconstructs the measured exterior link differences and goes to zero at infinity. By Gravity's existing far-field limit its leading term is m μ/radius, where μ = 1/(4πR). This is a potential inferred from a first current response. A pointwise inverse-square acceleration of a body does not follow from the potential limit alone.

For a **conditional** comparison use the outer-wave ruler from Metric, with squared speed factor F. The directed C19 spatial moment contributes a factor of 12 to an isotropic smooth gradient and the corresponding outer speed squared is 12 F in the same lattice variables. This motivates testing λ = m/F. See LeanMetric's `zoom_zero` and the [optical normalization](LightDeflection/Response.lean). Interpreting λ as the ratio of a physical mass parameter to the clock strength would additionally require a transport theorem for a stable falling probe and consistent physical distance, time and speed measurements. A fixed-step charge release alone cannot justify that interpretation.

[MassCompare](LightDeflection/MassCompare.lean) divides the earlier [normal-entry optical result](LightDeflection/Split.lean) by each candidate λ. The sign convention below is outward positive.

| Probe preparation | Candidate λ | Conditional signed coefficient | Slow angular weight required for −4 |
|---|---:|---:|---:|
| Locally matched | 0.34288 to 0.34289 | −2.203 to −2.195 | 68.0% to 68.1% |
| Uniform ambient | 0.4419 to 0.4420 | −1.710 to −1.703 | 87.2% to 87.4% |

The previous normal-entry example fixes the slow share between 38.03% and 38.06%. The required shares are diagnostic consequences of requesting −4. They are not predictions or proposed replacements. The previous clock-normalized exclusion remains valid in its own units. Neither candidate yields 4 for the actual optical example. The complete outgoing pulse is still a separate question.

## 5. What remains for Stage 15

Start with an independently selected, localized massive state that transports its surrounding χ field. Show that it survives and define its center and inertial response without using light bending. Compare releases over a finite physical interval after initial transients and derive any common acceleration at large separation from the same source. Test shape, internal phase, orientation, strength and resolution dependence at fixed physical scales. Only then identify a measured GM and apply it to a matched outgoing light observable. The current proof settles preparation dependence of the initial charge measurement. The stable-body mass calibration remains open.

### Reuse and verification

The earlier local Metric investigation (RELEASE.md, BODY.md and the Release, Downhill, FluxScale and FirstResponse modules) already established preparation dependence for different shapes. This stage holds the release shape fixed, varies the previous layer and derives the result on the actual lens background. The pinned public Metric edition contains the rotating determinant. The proofs here use its determinant, Gravity's point-source and energy theorems, Gauge's charge and flux, and the lensing repository's native infinite-lattice evolution and bond cancellation. They do not import a private Metric checkout or a numerical detector table. Run `python -X utf8 check_pins.py` and `python -X utf8 verify.py`.

The full local build and compiled axiom audit passed for 254 modules. The ten Stage 15 modules add 67 theorems. All 15 dependency pins passed verification.
