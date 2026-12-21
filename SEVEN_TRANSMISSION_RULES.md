# Seven discrete transmission rules for the control

[Fixed two-station preparation](RECIPROCAL_SIGNAL.md)

**Result.** The site law and two independent loss estimates are proved. An exact force test now characterizes survival of the later detector reading. A sufficient theorem combines transport, detection and positive coordinate speed. Its uniform hypotheses remain open for the chosen nonlinear launch. No simulations or changes to the action or the preparation.

This work continues V405-LENSING-RECIPROCAL and V405-LENSING-CLOCK-RULES. The new issue is whether a signed transfer through a plane actually touches the detector and produces a surviving reading. A link can jump across the detector's entire depth layer. Stored energy can change even when there is no net through-going wave.

Use the v40.5 centered dynamics with χ and Ψ. The prepared amplitude is one, a = 1/n, native tick h = 1/19, sampling ends at N = 76n, and the two stations are m = n, 2n at depths z = 2m. The control includes the populated background. No sources, bodies or lensing angles enter this calculation.

## 1 and 2 · Energy entering and leaving one site

[SiteLedger](LightDeflection/SiteLedger.lean) splits each signed transverse χ carrier flow f into incoming max(0,f) and outgoing max(0,−f). Each outgoing amount is exactly the receipt at the opposite end of the same link. This uses [Carrier.reverse](LightDeflection/CarrierEnergy.lean) and the C19 reverse-neighbor identity.

The sum of all incoming and outgoing amounts at a site in a single update is at most the sum of its carrier energies at the two adjoining time layers. This bound uses [the existing link-square estimate](LightDeflection/LinkSquares.lean). It holds without assuming forward-only motion or an eigenmode.

## 3 · Exchange with the other degrees of freedom

At a site put uₖ = χₖ[0], the first transverse component, and let ⟨x,y⟩ be the real part of x times the complex conjugate of y. Define

    Aₖ = |Ψₖ|² + 3 (|χₖ|² − 361)⁵ / 19⁸
    Bₖ = ⟨uₖ,uₖ₊₁⟩ / 2
    Rₖ = Aₖ Bₖ
    Pₖ = (2/361) adj(Ψₖ, Δ⁺(χₖ ∧ Ψₖ))[0]

[ExchangeWork](LightDeflection/ExchangeWork.lean) proves the exact signed exchange formula

    Xₖ = (Aₖ₊₁ − Aₖ) Bₖ + ⟨Pₖ₊₁,uₖ₊₂ − uₖ⟩ / 2 − (Rₖ₊₁ − Rₖ).

R is a signed endpoint term. When A is constant, the entire on-site contribution reduces to the two endpoints after summing in time. Taking absolute values too soon would count some reversible motion repeatedly. The area coupling still contributes, even when A is constant.

## 4 · What stays at a site

For any finite window starting at zero, [siteLedger](LightDeflection/SiteLedger.lean) gives

    final carrier energy + total sent
      = initial carrier energy + total received + total signed exchange.

The stored carrier energy is nonnegative by the earlier [carrier proof](LightDeflection/CarrierEnergy.lean). It contains both the change in the field and the energy assigned to its neighboring links. The signed exchange prevents use of a free-wave conservation equation inside the populated region.

## 5 · Accumulated loss across the strip

[LossControl](LightDeflection/LossControl.lean) proves two different finite estimates.

* Summing the positive part of each net strip loss gives a bound by the sum over sites and updates of (|F|² + |uₖ₊₂ − uₖ|²)/4, where F = −Aₖ₊₁ uₖ₊₁ + Pₖ₊₁. This controls gross loss after netting the sites at each step.
* The absolute value of the **net** strip exchange is bounded by the sum of the absolute loading changes times |B|, the absolute area work and the absolute endpoint differences. This preserves time cancellation in R.

[StationFloor](LightDeflection/StationFloor.lean) subtracts the smaller of the actual gross loss and the latter net bound, then subtracts the final stored carrier energy. For n ≥ 2 the initial strip energy is zero. The resulting quantity is a lower bound on the far signed flux sum. A positive lower bound uniform in n still requires control of those field-dependent terms.

## 6 · Does the station receive transported energy?

[CutTrace](LightDeflection/CutTrace.lean) proves a discrete summation by parts. With uₖ(z) the transverse χ component at depth z, set

    bₖ = 8 [uₖ(z−1) − uₖ₊₂(z−1)] + uₖ(z−2) − uₖ₊₂(z−2).
    J = Σ ⟨uₖ₊₁(z), bₖ⟩.

The exact signed cut sum equals J plus the link from z−1 to z+1 and a difference of endpoint terms. The long link bypasses the station. [CutReading](LightDeflection/CutReading.lean) removes that link and the endpoint difference from a lower bound on the cut sum, leaving a lower bound j on J. For any t ≥ 0, completing a square gives

    a Σ Iₘ(k) ≥ a [2 t j − t² Σ |bₖ|²].

The time sums on the right end at N−1. The left includes the final nonnegative sample at N. The free variable t is a proof weight. It changes no physical parameter. [LaterPassage](LightDeflection/LaterPassage.lean) proves that a uniform positive right side at both stations, with positive guaranteed far flow, implies positive signed cuts and positive direct sums and leaves at least half that minimum in the late reading once n is large enough. The condition is sufficient. Failure of this bound does not prove loss of the signal.

### An independent necessary and sufficient force test

Use the exact [χ and Ψ residual forces](LightDeflection/ReceiverDrive.lean), which remove the populated restoring term and retain the nonlinear local and neighboring contributions. For each endpoint after first contact, multiply successive forces by the matching rotating phases and sum them before taking magnitudes. Add the magnitudes from both fields and both rotation signs. Call that result S(k) using [WakeScore](LightDeflection/WakeScore.lean). The signs and phases inside each sum matter.

Let I be the sum of the station intensities at k = m+1 through N, U the sum of S(k)² over the same range, E = (N−m)[2 (1/20)ᵐ]² and I₀ the intensity at first contact k = m. [ForcePair](LightDeflection/ForcePair.lean) and [ForceTotals](LightDeflection/ForceTotals.lean) give

    I ≤ 13 (U + E)
    U ≤ 48 I + 24 I₀ + 3 E.

[ForceDecay](LightDeflection/ForceDecay.lean) proves aE → 0. The previous first-arrival estimate gives aI₀ → 0. Thus [forceIff](LightDeflection/ForceSurvival.lean) proves, for any station sequence n ≤ m ≤ 2n,

    eventually aI ≥ some fixed positive number
      ⇔ eventually aU ≥ some fixed positive number.

The constants on the two sides may differ. This tests detection. A locally excited oscillation could also pass this test, so directional transport needs separate evidence.

### A single signed sum that would suffice for detection

[ForceRamp](LightDeflection/ForceRamp.lean) and [RampTest](LightDeflection/RampTest.lean) give a smaller target. Let α be the control χ rotation and fₖ the exact χ residual kick at station m on layer k+1. Define

    R = Σ_{k=m}^{N−1} (N−k) Re[conj(α)^(k+1) fₖ].

Every kick contributes to each subsequent partial sum. That is why earlier kicks receive more weight. The sign is retained until after all terms are summed. For any real t, the proof gives aU ≥ 2t aR − 76t². If |aR| ≥ ε > 0 eventually, choosing the appropriate sign for t = ±ε/76 gives aU ≥ ε²/76. This works without any assumption about the other three phase projections. A small R would be inconclusive because a different projection could survive. No lower bound on R is assumed in the fixed preparation.

## 7 · Does a positive repeatable speed follow?

[TimedPassage](LightDeflection/TimedPassage.lean) uses the actual χ clocks. Let lagₘ be the scaled time between first possible contact at station m and the intensity-weighted center of its entire record. Each lag is nonnegative. The two-shot travel time is exactly

    Tₙ = h χref/19 + lag₂ₙ − lagₙ.

Only the **difference** of the two lags must converge. If it tends to δ > −h χref/19, the measured interval is eventually positive and the coordinate speed tends to √2 / (h χref/19 + δ). This avoids assuming that the two pulse shapes or lags match. A near station holding energy too long could reverse the time ordering. Neither individual nonnegativity nor finite detection rules this out.

## What the combined theorem still needs

[transitTest](LightDeflection/TransitTest.lean) specializes to D = 76. To apply it without assumptions one must prove both of the following for the actual nonlinear recurrence.

1. The guaranteed far signed flow is eventually positive and the two detector lower bounds stay above one common positive constant. The proof weights may vary with n. This is one sufficient route. The independent force test may be used together with a separate proof of directional transfer if the flux bounds are too weak.
2. The lag difference has a limit strictly above the negative first-contact gap.

The theorem does not assert that a positive time-integrated flow is forward at every update. It gives no calibrated physical speed, no assertion of full escaping radiation, and no value for K, L or L/K. As a negative control, shortRejected proves that the same sufficient criteria eventually fail for **every** positive margin at D = 2.

## Reuse and checks

The new proofs use the established C19 history, contact estimates, [link energy](LightDeflection/LinkSquares.lean), [residual forcing](LightDeflection/WakeScore.lean), [receiver clock](LightDeflection/StationClock.lean) and [guarded strip](LightDeflection/StripBound.lean). The local Maxwell Transport and Radiation theorems address the incident wave. Metric's OpticalBridge.speedLimit needs a supplied limit and scale hypotheses. Dark Matter's Budget2.sustained concerns a dip of an axial field and Dark Energy's CurrentFloor.speed_link concerns a phase current. None of those conclusions bounds the later received power on this coupled launch. All observations above are analytic.
