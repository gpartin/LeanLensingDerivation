# Which direction pairs carry the initial gravitational response?

At the first update of the existing two-site release, the matter current runs along just one diagonal. Six pairs give zero on the matter side. All seven light pairs and the centered optical energy and work term still enter the comparison. The equations do not force cancellation for every admissible finite sample. The balance for the intended moving body and escaping light remains undetermined.

[Lean proofs](LightDeflection/ReleaseScale.lean) · [Joint channels](JOINT_CHANNELS.md)

## One diagonal carries the first movement

Use the unpushed [Stage 15D preparation](LightDeflection/PushLaunch.lean) on an inner site j with positive lateral label and the adjacent outer site i. The two-site probe starts at rest. The first update can move charge between them. The surrounding sites have zero area field W = χ × Ψ on that layer by [Matter.noOuter](LightDeflection/PushLink.lean). At the preceding layer W is zero everywhere. A link with zero W at either end carries no phase current. The only steps joining the two sites are 15 and 16.

Let U denote the charge-corrected, normalized matter row `correctedBody`. For the pairs (4,2), (3,5), (6,10), (11,7), (8,12) and (13,9), both entries vanish. For the remaining pair, Lean gives

    seven(U) = 2 [U₁₅ − U₁₆]
    ∂ₛ seven(U) at zero = 2 F(a) [D(j) − D(i)] > 0, for a ≠ 0
    F(a) = fallScale(a) = 4 a² H g / 361.

Here s is native source strength, D is the weak clock response `dclock`, a is the real transverse χ amplitude, and H and g are the fixed [matter constants](LightDeflection/MassScale.lean) H = (1/19)² and g = χref² (1 − Stage2.slope). The factor 2 comes from measuring the full difference of lateral labels. The source-free center radius is lateral(j) + 1 labels. This uses the actual charge weights, including the change of charge with the source. See `radiusLaw`, `sixVanish` and `diagonalSlope`. Current can spread to other directions at later updates.

## Why the seven-pair identity alone cannot give four

Use the same optical record, exterior source, observer units, charge, radius and zero push. As a diagnostic compare two separate releases with a and 2a. Let M be the calibrated first reading, L the calibrated optical reading, and c a candidate coefficient. At positive source conversion, M > 0 for a ≠ 0. The second preparation gives 4M. The difference of the two residuals is exactly

    (L − c M) − (L − c · 4M) = 3 c M.

At c = 4 the gap is 12M. At least one absolute residual is at least 6M. Theorems `separate` and `obstruction` use [the full signed expression](LightDeflection/JointChannels.lean), including the beam energy, work and boundary terms. This argument takes any supplied light sample and positive lag. It makes no assumption that the physical scattering limit exists. The 4 in 4M comes from squaring twice the amplitude. It has no bearing on the value of Einstein's coefficient.

Changing a changes the probe's response to a push, too. Dividing by that separately measured mobility removes the amplitude dependence by [Matter.normalizedResponse](LightDeflection/PushSlope.lean) and `pushNormalized`. The comparison uses acceleration itself. The diagnostic does not change the preparation or divide its acceleration by mobility.

## Independent radial calibration of the release

Each measurement here is a fresh release. Take jₖ = (0,k,−k), so iₖ = jₖ₊₁. The measured clock tail gives k D(jₖ) → μ/√2 by [Matter.farCalibration](LightDeflection/MassCompare.lean). Let Aₖ denote the initial slope above. The interior clock differences cancel exactly in a radial sum.

    N Σ(k = N to 2N − 1) Aₖ = 2 N F(a) [D(j_N) − D(j_2N)] → F(a) μ/√2.

The sum runs from N through 2N − 1. Equivalently, N² times the mean slope has a positive limit. This is an averaged inverse-square result. Differentiating a leading 1/r asymptotic term pointwise would require more information. See `bandLaw` and `bandLimit`.

At refinement n write d for measured length per lateral label, τ for the time conversion, γ = ds/dσ for the source conversion and ρ = χref/19. Measure the change of acceleration in the existing units γ d Aₖ / τ². Integrate it over the radial interval [2dN, 4dN] using width 2d per cell. Divide by the integral of 1/r² over the same interval. The result equals the weighted sum of the individual release calibrations, with weight 8N/(2k+1)² for cell k (`weighted`).

For the [point-source convention](LightDeflection/Point.lean) s = σ / mesh, take the mesh along this diagonal to be √2 d, since its Euclidean lattice radius is √2 k and its measured radius is 2dk. Under that convention, if the control lag converges to T > 0 and N grows without bound,

    K_release = F(a) μ (T / ρ)² > 0     for a ≠ 0.

Theorems `integralLaw`, `scaleLimit` and `scalePositive` derive this from matter and a timing standard without using a bending angle. With N = n this compares the interval whose endpoints tend to T and 2T. For a bounded convergent γ instead, `releaseFades` shows the single release at jₙ tends to zero in calibrated units for finite limiting lag. The physical source convention and stable timing must be justified jointly. Picking a conversion to enforce a positive answer would be circular.

## What still decides the coefficient

The release does not track a translating localized body after its initial adjustment. The measured charge center could shift because the probe spreads. The first missing comparison is the later change in its normalized endpoint currents, including the six initially absent pairs. It must be controlled at inverse-square order for the moving body and its matched free control. The full optical energy and work moment minus the seven weighted pairs must also be controlled for the escaping pulse using the same units. No implication from an averaged first update to a late pointwise acceleration or a unique escaping angle was used. No simulations.

## Reuse and validation

This continues V405-LENSING-JOINT-CHANNELS-20261219 at local 330cf96f23d1d8394564776c45533498a5e6c3d8 plus the working tree. Pinned Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, Metric baecb6ed73140d018e817291b609d29e85c48594, Maxwell 8ba1c40fa36fa88d01a8c658680f2f33d920c64f, Gauge f6de20bd2b62e6c4960f279b0f2e3745242ec32e and Core 256162ba4119650411258c4776638458ad21a481 remain unchanged. Local and refreshed public discovery informed the check. Gauge's light agreement requires an empty matter sector. The Lorentz rest current and finite DarkMatter compact comparison do not establish slow translation. This calculation reuses Matter.radialLink, sourceSlope, chargePair, noOuter, uniqueStep, nearer, normalizedResponse, farCalibration, Ranging.alignSample, timeRatio, Joint.correctedExact and nativeCombined.

The incremental single-worker owner audit covered 567 modules and the 34 new theorems. The 15 dependency pins passed separate checks.
