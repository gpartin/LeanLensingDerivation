# Stage 14k · Following a pulse past a point source

**We derived the two-detector measurement from the native lattice equations. The value of the outgoing coefficient remains open.** The distinction is practical. Light can enter a detector region, pass through it, or cross the boundary again in the opposite direction. A short sideways reading near the launch cannot distinguish those possibilities.

This local extension builds on [Stage 14j](EINSTEIN_COEFFICIENT.md). The separate optical calculation still excludes the weak-field magnitude 4 for its stated two-mode averaging rule. This calculation does not use that rule. It uses the finite Maxwell preparation and the evolving χ and Ψ fields from the pinned projects. There is no fitted deflection, ray law or simulation.

## 1. Place the launch and two detectors

Use lattice coordinates i = (i₀,i₁,i₂). The beam travels along (0,1,1). Define depth d = i₁+i₂ and lateral coordinate ℓ = i₁−i₂. These axes have the same scale. In the aligned geometry the leading site j has j₀ = 0, d(j) < 0 and ℓ(j) ≥ 2. Its partner lies two depth units behind it. The point source is at the origin. The coordinate impact distance is B = ℓ(j)/√2. The signed lateral arm of a site is a(i) = ℓ(i)−ℓ(j).

The planes are at depths u−½ and v−½, with 0 < u < v. Put H = v−u. Both are downstream. Taking a difference of centers removes a common lateral displacement. The angle still describes this pair of planes until a distant limit is proved. The coordinate labels do not set the physical length of a lattice step.

## 2. Measure every crossing

[Flight](LightDeflection/Flight.lean) reuses the [native link current](LightDeflection/Current.lean) from the χ and Ψ force terms and their centered displacements. For each source strength s, compare the launch with an empty launch at the **same** s, using the same splice and gravitational preparation. Summing over the three field components k and updates 0 ≤ n < N gives the signed work on an oriented link from neighbor l into site i,

    J(i,l) = Σₙ Σₖ [current(launch,n,k,i,l) − current(blank,n,k,i,l)].

The blank subtraction removes work that the prepared background would have produced by itself. It retains the changes that the pulse induces in the background. A signed difference need not be positive.

A link crosses detector t when d(l) < t ≤ d(i). Count each link once from the downstream endpoint, including links that skip a depth layer. The crossing coordinate is the midpoint arm w = [a(i)+a(l)]/2. For a depth jump of two, both arms coincide. For a jump of one, the half-integer plane bisects the link.

    Fₜ(N) = Σcrossing J,        Mₜ(N) = Σcrossing w J.

F measures net work through the plane. M measures which side received more, weighted by distance from the incoming axis. The aperture grows with N. The existing finite-propagation theorem plus one neighbor shell covers both orientations of the centered displacement. The theorem `complete` proves that a larger aperture changes neither reading at any finite cutoff. The empty launch and the launch with zero source strength serve different roles.

## 3. Track what stays between detectors

[FlightBalance](LightDeflection/FlightBalance.lean) cancels interior links with their reverses. Let Rᵢ be the launch-minus-blank difference of the change in native energy at site i **after subtracting the accumulated discrete remainder** from [the existing budget](LightDeflection/Meter.lean). Let Tᵢ = ½ Σₗ [a(i)−a(l)] J(i,l). For the slab u ≤ d(i) < v,

    Fᵤ − Fᵥ = Σslab Rᵢ,
    Mᵥ − Mᵤ = Σslab (Tᵢ − a(i) Rᵢ).

These are exact equalities for every finite observation time at every strength. The first accounts for unequal readings. The second shows why a sideways current on its own can be misleading. Material left on one side of the slab changes the first moment of the outgoing pulse. Dropping the remainder would assume an energy conservation identity that the discrete calculation has not established.

## 4. Separate the front from the rest

[FlightCone](LightDeflection/FlightCone.lean) proves a bound on the crossing arm for the two-site launch. Any link with nonzero accumulated contrast satisfies

    |w| ≤ d(j) + 2(N+1) − t.

Beyond that depth no work has arrived. At the outermost allowed plane the first moment is exactly zero for every strength. This statement neither assumes nor proves that the signal there is bright enough to measure. It controls an extremal support boundary. It does not assert that every early time window is straight.

## 5. Accumulate the whole record

[FlightCenter](LightDeflection/FlightCenter.lean) proves an exact centering check by reflection. For a symmetric launch, Mₜ(N) vanishes at s = 0 for all N. The reading therefore measures a change due to the source.

To pass to infinite time, the [existing Tail condition](LightDeflection/Complete.lean) asks for summable bounds on successive increments and their source difference quotients near zero strength, separately for flux and first moment. Each detector also needs positive source-off net transmission. These conditions, called `Passage`, are hypotheses. They have not been proved for the nonlinear launch. They permit the weak derivative to be obtained from the complete time sum.

Write Fₜ and Mₜ without a cutoff for their complete values. Define Yₜ = Mₜ/Fₜ. A prime denotes the derivative with respect to s evaluated at zero. Then

    Yₜ′ = Mₜ′/Fₜ(0),
    θ = arctan[(Yᵥ − Yᵤ)/H],
    C = (B/μ) θ′ = B (Yᵥ′−Yᵤ′)/(μ H).

Here μ is the inverse-distance clock coefficient from [Point](LightDeflection/Point.lean). The reference for comparison is [the weak-field point-mass result, equation 7](https://lweb.cfa.harvard.edu/~loeb/Photos/a_l.pdf#page=2), with sμ compared to GM/c² by the far clock signal. Outward is positive, so the benchmark is −4.

[FlightAngle](LightDeflection/FlightAngle.lean) also recovers C directly from the slab. Take D(N) = Σslab (Tᵢ−a(i)Rᵢ) and K(N) = Σslab Rᵢ at s = 0 for K. Then

    C = lim as N → ∞ of B [D′(N) + Yᵤ′ K(N)] / [μ H Fᵥ(0)].

This uses the first detector's calibrated response and the second detector's total. The correction Yᵤ′ K(N) matters if the two totals differ. The proof does not assume equal transmission or freely moving rays.

## 6. Forward crossings and returns

[FlightReturn](LightDeflection/FlightReturn.lean) first sums the three components at each link and tick, separates the positive and negative parts of that total current, then subtracts the matching blank. Each directional contrast is signed. Splitting the net difference into positive and negative parts afterwards would give a different result. The forward-only and reverse-only apertures have the same coverage guarantee and centered source-off moment as the net measurement.

    Forward = Net + Return.

This holds separately for both F and M at every finite cutoff. Here Return uses the magnitude of the negative current before blank subtraction. Forward counts every forward crossing, including a repeated one. A return across a plane need not be a reflection at the source.

If the return totals converge near zero strength, are differentiable there, and forward transmission at zero strength is positive, put Pₜ = return flux at zero and Qₜ′ = derivative of the return first moment. Then the correction at a plane is

    βₜ = (Qₜ′ − Yₜ′ Pₜ) / [Fₜ(0) + Pₜ],
    θforward′ = θnet′ + (βᵥ−βᵤ)/H.

The proof accounts for the possibility of a directional correction. It supplies no estimate that forces βᵥ−βᵤ to vanish. Direction selection involves a maximum, so even smooth signed current need not give a differentiable positive part. Those extra hypotheses are separate from the net passage hypotheses.

## 7. What a coefficient of 4 would require

[FlightScale](LightDeflection/FlightScale.lean) specializes to the two-site launch and planes t = d(j)+2(k+1), with increasing integer cutoffs k. This aligns each detector with an extremal support boundary from section 4. The source derivative of Mₜ up to that cutoff is zero. Summing only the **later** changes and dividing by Fₜ(0) gives Yₜ′ exactly. The corresponding sum of absolute changes divided by the same positive flux is called the variation at that detector.

Consider any sequence of these geometries with H/B → ∞ and passage at every pair of planes. Take complete time records at each geometry before moving farther away. The following are proved for the net reading.

* If the sum of the two variations stays bounded as H/B grows, C tends to **zero**. This is a conditional result. Finite variation at each detector does not establish one common bound.
* If C tends to **−4**, the inward difference Yᵤ′−Yᵥ′ must diverge. For every q < 4 it must eventually exceed q μ H/B. A finite sideways shift common to both planes would cancel. A lasting change in direction instead separates the measured centers more as the distance between planes grows.
* For a forward-only reading the correction from section 6 must also be controlled. The net bound alone does not transfer to that measurement.

Here the quantity allowed to grow is a **spatial moment response**, not the total energy of the pulse. Moving a fixed amount of energy farther from the axis can give a larger moment.

## What has yet to be derived

The equations fix every finite-cutoff sum. We do not yet have long-time estimates for the launched solution that prove positive transmitted contrast, justify the infinite time sums, or fix the sign and magnitude of the growing lateral response. The results above do not prove or disprove the Einstein coefficient for the complete pulse.

The next analytical target is to control the signed sum in section 5 on downstream slabs whose length grows with distance, including the correction from unequal totals. An absolute bound on the net change at one nearby detector cannot give that result. For a physical far-field comparison, send the launch upstream and both planes downstream relative to B, justify how forward signal and returns separate in that limit, and connect the detector coordinates and point clock to independent χ-based ranging and gravitational mass measurements. The scaling theorem only requires H/B → ∞, so it also covers sequences that do not realize this whole geometry.

### Verification

Run `python verify.py` for the compiled declaration audit and `python check_pins.py` for pinned dependencies. Stage 14k adds seven local modules. The focused LeanPool V1 submission is unchanged.
