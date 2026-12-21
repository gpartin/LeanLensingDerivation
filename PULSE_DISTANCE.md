# How the source enters the full light deflection

20 December 2026 · [Lean source](LightDeflection/PulseDistance.lean)

**Finding.** Every off-axis mirrored pair has a stronger source field on the side nearer the origin. The measured turn weights those differences with signed coefficients. Lean now separates those two ingredients over every finite observation window and bounds how a nonzero inverse-impact signal could survive. The calculation has not established an inward turn for the populated family.

## What is being measured

The lattice evolves the existing complex χ and Ψ fields with the v40.5 directed C19 area and spring action, V3.7, native step 1/19. Keep the tandem launch, populated point-source history and matched control. No trajectory, refractive law or matter calibration enters this calculation.

Two upstream planes and two downstream planes measure the change of direction after subtracting the control. The [four-plane proof](PULSE_FLYBY.md) retains the net energy at each plane, including return crossings. Each signed coefficient uses the [same four planes](PULSE_BALANCE.md) and those four separate denominators. The result is conditional on the existence of the four valid readings in the sample.

## Exact sum for any cutoff

Let B be the positive impact label, N the number of recorded updates, G the lattice Green function and i* the reflection of a site i across the beam. X is the impact label times the inward turn derivative at zero native source strength. For each i, cᵢ is the signed response to a unit change of the input profile there, evaluated on the unmodified control.

    X = Σᵢ G(i) cᵢ
      = Σᵢ on the source side [G(i) − G(i*)] cᵢ

The proof extends the fixed-radius [source expansion](LightDeflection/PulseSource.lean) to a domain reaching 2N+4 steps from the tandem launch. This domain suffices. A smaller one may also work. It includes the neighbor required by the initial population Laplacian. The original tangent recursion carries all later field interactions. Unit inputs are a linear decomposition of the derivative. They do not represent extra physical launches.

`antisymmetric` pairs opposite responses. `kernel` removes the common field and all sites on the mirror. `positive` gives G(i) − G(i*) > 0 on the retained half. The terms cᵢ still contain the directed flux, phase and response of the pulse. No sign was assigned to them.

## Distance and sign

With rᵢ the lattice radius, set Rᵢ = 1 + rᵢ, g = 1/(4π), eᵢ = Rᵢ G(i) − g and wᵢ = cᵢ/Rᵢ. The extra one keeps the expression defined at the origin. The correction retains the exact kernel everywhere, including that site. Gravity's inverse-distance asymptotic and decay prove eᵢ tends to zero outside finite sets.

    M = Σᵢ on the source side g (1/Rᵢ − 1/Rᵢ*) cᵢ
    X = M + Σᵢ eᵢ wᵢ

Let U = Σᵢ |wᵢ| over the full domain. For every ε > 0, `tight` gives one finite set S of input sites, independent of all four detector locations and N. If Dₛ is the signed correction from S within the domain, then

    |X − (M + Dₛ)| ≤ ε U.

For an aligned measurement with physical miss distance b, let θ′ be the control-corrected turn derivative with the source conversion. The measured value is in radians per unit source strength. The theorem `enclosure` proves

    |θ′ − (M + Dₛ)/(√2 b)| ≤ ε U/(√2 b).

Thus M + Dₛ > ε U certifies an inward response for that record. A negative upper endpoint gives an outward response. The existence of S follows from the kernel limit and supplies no numerical cutoff. The numerator depends on the history, distance and recording window. An explicit factor of 1/b by itself does not establish a nonzero 1/b law.

## A necessary test on the lateral response

Write yᵢ for the lateral label and W = Σᵢ |1 − yᵢ/B| |wᵢ|. This measures how far from the mirror the source inputs influencing the detector lie, weighted by their effect on the reading. It is distinct from the intensity width of the light pulse.

The reflected radius is larger on the source side. The exact squared-radius difference is 2B(B − yᵢ). The theorems `radialArm` and `widthBound` give |M| ≤ 2g W. The theorem `uniform` gives a bound on the full record. For each ε > 0 there are constants K and C > 0 independent of the pulse duration such that

    B > K  implies  |X| ≤ ε U + C W.

As B grows, if U stays bounded and W tends to zero, `narrow` proves X tends to zero. With alignment this forces b θ′ to tend to zero. This does not rule out smaller turns. If the actual coefficient is nonzero and U stays bounded, the weighted lateral moment W cannot tend to zero. A wide response still permits cancellation.

## Remaining question

For the actual populated preparation, can the signed response from both sides of the pulse retain a positive leading term after the full passage? When U stays bounded and each fixed site's active wᵢ vanishes, `transfer` proves that M and X have the same limiting value whenever either limit exists. If the fixed sites retain a contribution, keep the correction in `enclosure`. Neither condition is built into the launch.

A positive limit L of X gives b θ′ → L/√2 on the aligned family. For each sufficiently advanced record the sign also holds for sufficiently small positive sources and positive forward readings. The allowed source interval can depend on the record. No uniform source interval, completed scattering limit, identification of escaping energy or physical scale has been assumed to follow from these finite identities. Einstein's coefficient still needs the independent matter response and the comparison.

Local working tree on 284352eb7b57443b422104886e9e9c8839aa8028. Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d and C19Core 256162ba4119650411258c4776638458ad21a481 unchanged. The proof extends the finite expansion algebra in PulseSource while retaining its launch, tangent and reflection results. Discovery covered 24 local checkouts and the cached public index without live refresh. No simulations.
