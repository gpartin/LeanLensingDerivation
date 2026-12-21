# Accumulated deflection and the missing scattering limit

20 December 2026 · [DirectTurn.lean](LightDeflection/DirectTurn.lean)

**A fixed four-plane record gives zero for the coefficient of 1/B when distance goes to infinity first.** This does not settle the complete flyby. The order of limits matters.

## Experiment and exact accumulated result

The lattice sites carry the same complex χ and Ψ fields under the v40.5 flat V3.7 directed area and spring equations at step 1/19. Use the populated point-source history and the existing two-site Maxwell launch at pitch π/3 along (0,1,1). An observer measures the change in the transverse χ energy direction after subtracting the control. Both fields, including their phase and amplitude variations, enter through the coupled native tangent equations.

Start with any valid tandem sample with two upstream and two downstream planes, fixed observation cutoff N and positive net control readings. Translate the launch by (a,u,−u) with nonnegative integers a and u. Its depth stays fixed. The lateral label B increases by 2u. The source remains at the origin. The proof transports the initial data, evolution, energy and detector weights. It preserves each plane's control reading and all return crossings through N.

Let B₀ be the original lateral label. Let i′ be the translation of a site i on the source side of the original sum and i′* its reflection across the new beam. G is the source Green profile. Let cᵢ be the [full signed response](LightDeflection/PulseDistance.lean) to a unit input at i, including B₀. The [direct identity](LightDeflection/DirectTurn.lean#L230) for the weak turn derivative θ′ in native source units is

    B θ′ = Σᵢ B [G(i′) − G(i′*)] cᵢ/B₀.

## Fixed recording window

Take a = 0 and increase u. With dᵢ the original lateral gap to the mirror, M = Σᵢ dᵢ cᵢ/B₀. The theorem [accumulated](LightDeflection/DirectTurn.lean#L482) proves

    B² θ′ → (2√2 / 4π) M.

Both site radii divided by B approach 1/√2. The [uniform Green difference estimate](LightDeflection/TurnGradient.lean) gives the leading difference even for neighboring sites. The finite sum then gives this limit. The proof does not fix the sign of M. If M vanishes, the decay is faster than 1/B².

Thus B θ′ → 0. Increasing distance with a fixed recording time cannot recover a nonzero 1/B coefficient. A larger impact can require a longer flight, a longer recording, and greater separation of the planes. No estimate here permits exchanging the limits.

## Geometry obstruction

[Ranging.Aligned](LightDeflection/SharedRange.lean#L73) uses B = j₁ − j₂. Coordinate j₀ is perpendicular to the flight as well. At u = 0, changing a changes the actual offset while preserving the recorded impact, the control plane readings, the exposure and the matter probe.

For any sequence of aligned tandem samples with positive material readings, [sameReadingZero](LightDeflection/DirectTurn.lean#L335) constructs offsets for which the reported ratio tends to zero. This is conditional on such records existing. It shows the alignment assumptions alone cannot force a universal nonzero ratio. It does not describe a fixed physical flyby.

## Question for independent review

Fix the launch in the source plane with j₀ = 0. For each physical impact b, refine at fixed geometry and follow the transmitted energy until the incoming and outgoing directions settle. Does the signed return and conversion contribution remain significant after multiplying the turn by b? The [four-plane observable](LightDeflection/PulseFlyby.lean) retains the four separate denominators. A sufficient error estimate for replacing the completed turn by a finite one is b times their difference tending to zero. The fixed-window proof has no such estimate.

Use the independent positive Newton calibration A and the same signal speed and source units. Only after establishing the physical family can the completed scaled optical reading X be compared with A. In the existing normalization C = 4 lim X/A. Four requires X → A. The sign and coefficient are open.

## Reuse and checks

Local working tree on LeanLensingDerivation 284352eb7b57443b422104886e9e9c8839aa8028. Reused PulseDistance.kernel, PulseArm.sharp, TurnGradient.uniformGradient, TurnGradient.shapeLaw and PulseFlyby.measuredSample. Inputs include LeanGravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, LeanMaxwell 8ba1c40fa36fa88d01a8c658680f2f33d920c64f and C19Core 256162ba4119650411258c4776638458ad21a481. Discovery included 24 local checkouts and a refreshed 21-repository public inventory. No simulation. The standalone Lean check passed for all 29 theorems. The owner audit log is in .lake/direct-turn-recheck.log.
