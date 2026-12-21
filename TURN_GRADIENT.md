# What survives in the whole pulse at large impact?

20 December 2026 · [Lean proof](LightDeflection/TurnGradient.lean) · [Previous bound](PULSE_ARM.md)

**We now have a leading expression for the field difference across the beam, with uniform error control down to one lattice label.** The expression applies to all recorded updates together. Its sign after weighting by the evolving light pulse is open. No value of the deflection coefficient follows yet.

## Why the previous estimate could miss the signal

Imagine two sites with nearly the same distance from the source. Each experiences a field of order 1/R. The difference can be of order 1/R². Knowing each field up to an error small compared with 1/R still allows an error larger than the entire difference. The new proof estimates that difference directly from the discrete equation.

The lattice stores the same complex χ and Ψ fields. This uses the Paper 45 v40.5 flat V3.7 directed area and χ spring equations with step 1/19. An observer reads the net transverse χ carrier energy current at two upstream and two downstream planes and compares the direction with the control. Both fields affect those readings through the coupled derivatives. This is the original tandem preparation and the whole carrier readout, with no single-frequency filter. The [pure-mode test](BRANCH_ID.md) alone cannot identify the outgoing contents of a broad pulse.

## Uniform estimate from the 19-point equation

Let B > 0 be the lateral impact label. For a source-side site i, let i* be its reflection in the beam centerline, dᵢ its gap from that line in labels, Rᵢ one plus its lattice radius and Rᵢ* the corresponding radius at i*. G is the populated source's static C19 Green profile. Write

    hᵢ = Rᵢ [G(i) − G(i*)]
    pᵢ = Rᵢ G(i) (Rᵢ* − Rᵢ) / Rᵢ*
    fᵢ = dᵢ / (B + Rᵢ)

For every ε > 0 there is one threshold for B such that at **every** source-side site

    |hᵢ − pᵢ| ≤ ε fᵢ.

The threshold is independent of the observation duration and plane positions. Using G(i) in pᵢ keeps the exact field at the near site, including the source itself. For fixed gap and Rᵢ comparable to B, the error in the unscaled difference is smaller than any fixed multiple of dᵢ/Rᵢ² for sufficiently large B.

1. Away from the source, the reflected difference and every linear transverse slope obey the same homogeneous 19-point equation. Subtract the slope and bound the two signs of the residual in a ball of radius L. The quadratic comparison function has discrete Laplacian 2. The reflection rule also treats a link crossing the middle in one step. See `linear`, `wallLaw` and `interior`.
2. Use the inverse-distance limit only on the outer annulus of the ball. Factor the radial difference before estimating it. For dᵢ ≤ L and L a small fraction of Rᵢ, `thin` recovers a factor dᵢ at the center. For larger gaps the original far-field estimate suffices. The theorem `uniformGradient` combines both ranges.
3. Near the source the far-field approximation at i would be invalid. The correction using G(i) instead leaves an error multiplied by Rᵢ/Rᵢ*. The reflected site recedes with B. This yields [allSites](LightDeflection/TurnGradient.lean#L371) without a source exclusion.

## The signed light measurement

Let aᵢ be [PulseArm.paired](LightDeflection/PulseArm.lean#L328). It combines opposite depths in the full derivative of the four-plane response before taking absolute values. The coefficients already include the Ψ phase, field strengths, all later χ–Ψ interactions, return crossings and the four separate normalizations through [PulseSource.physical](LightDeflection/PulseSource.lean), [PulseDistance.data](LightDeflection/PulseDistance.lean#L174) and [PulseArm.response](LightDeflection/PulseArm.lean#L349).

    S = Σᵢ pᵢ aᵢ            signed response
    H = Σᵢ fᵢ |aᵢ|          weighted sensitivity
    X = Passage.beam        measured turn derivative times the impact label

[wholePulse](LightDeflection/TurnGradient.lean#L425) gives |X − S| ≤ ε H on every valid finite record above the threshold. This holds even if H grows. It preserves cancellations across the entire history. It does not show that late returns are negligible or that a given finite record represents all escaping energy.

If B grows without bound and H remains bounded, X − S tends to zero. On aligned measurements, [angleLaw](LightDeflection/TurnGradient.lean#L457) gives b θ′ − S/√2 → 0, where b is measured impact distance and θ′ is the calibrated weak-source turn derivative. The boundedness hypothesis is sufficient for this route. It has not been proved for the evolving pulse. If H grows too fast, the finite inequality alone cannot justify the replacement.

## Decision for the coefficient

With the same hypotheses, smooth aligned matter readings and independently measured mean matter impulse tending to A > 0, [coefficientIff](LightDeflection/TurnGradient.lean#L467) proves both directions for any proposed coefficient c.

    optical / material → c    if and only if    S → (c/4) A

So S → A would give four. A different limit would exclude four. A positive S at one cutoff cannot settle either question. The remaining optical problem is to control the actual signed detector weights and their stability through escape. The [physical family and limits](PULSE_FLYBY.md) and the Newton calibration remain required. No selection by bending sign, trajectory assumption or simulation was used.

## Checks and provenance

Local LeanLensingDerivation working tree on 284352eb7b57443b422104886e9e9c8839aa8028. Reused LeanGravityDerivation dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d and C19Core 256162ba4119650411258c4776638458ad21a481. Newton's adjacent diagonal estimate concerns a particular path. The present moving reflection and varying observation window require uniform control. Discovery covered 24 local checkouts and a refreshed 21-repository public inventory. No dependency. The owner audit covered 610 modules including 20 new theorems. Pin and reference checks passed.
