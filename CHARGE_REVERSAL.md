# The sixth reading reverses the charge current

[Previous three transfers](CHARGE_RECOVERY.md) · [Lean](LightDeflection/ChargeReversal.lean) · [Integer checks](check_reversal.py) · [Forward cross-check](check_reversal_direction.py)

**The first outward shift is recovered. The recovery does not continue monotonically.** On the next reading the signed excess-charge center is still on the inward side of its source-free control, but it moves outward by more than the first loss. Hence even the sign of the mean acceleration can change when the end of the measurement changes. The sixth reading excludes extrapolating the initial recovery to sustained inward motion. It cannot decide the late-time coefficient.

## What reverses?

Write δ for the difference between the two positions and J for the difference between the currents, with positive inward. Both include all affected sites. Let L = −J₂ > 0. The previous comparison gave J₅ > 2L and δ₅ > 2.5(−δ₂). The new strict bounds are

    −2.5 L < J₆ < −L
    0 < δ₆ < δ₅ + δ₂ < δ₅.

One unit is the original outward displacement −δ₂, different for each launch. The charge center moved more than 2.5 units inward of the control by reading 5, then lost between 1 and 2.5 units of that lead. The first downward change after reading 5 exceeds 3L. It violates the earlier sufficient bound of 2L for every nonempty follow-up window. In this case we also have the reversal itself.

These statements apply to the same 9 × 3 × 3 mixed launch, each of 53 independent start offsets, each fixed integer B ≥ 50 and sufficiently weak positive source. No common interval of source strengths over all radii is asserted. The position includes outgoing charge. We cannot assign this reversal to a localized electron or declare its gravitational force repulsive.

## Coordinate conversion

The joint acceleration uses the change of velocity divided by elapsed time. Let m be the start, N the number of acceleration readings, Q the total positive excess charge, and J′ the derivative of J at zero source. The common time step is 1/19. The mixed reading uses −(y−z)/2. The aligned chart uses −(y−z). The theorem fullChart converts between them before applying the ruler. Using the earlier exact continuity and telescoping identities gives the derivative of the mean acceleration in the full chart,

    A = 38 [J′(m+N+1) − J′(m+1)] / (Q N).

The factor 38 is twice 19. Changing charts affects magnitudes. With m = 1 the endpoint pair 2 and 5 gives a positive response. With endpoints 2 and 6 the response is strictly negative. For the latter window a nonnegative optical reading gives a strictly positive signed residual for every positive candidate, including four. No sign of the physical optical limit is assumed. The comparison requires post-transient windows under refinement. These early windows cannot substitute for them.

## What would decide the long-window calibration?

Put P = 38 g M / Q, with g converting source strength and M the aligned mass scale including the radius, ruler and observed clock lag. Then the calibrated response is P times the change of J′ divided by N. The theorem requiredGrowth shows that positive calibration K forces that weighted change to exceed (K−ε)N eventually for each ε > 0. Bounded weighted endpoint differences rule out positive calibration as N grows. Bounded field values alone do not bound their derivatives. Accumulated inward displacement alone does not supply the required growth.

The field split gives a concrete source of linear growth. At each exterior site i let Ωᵢ be the derivative of the local matter rotation angle per tick. From the previously proved real and imaginary rotor derivatives,

    Ωᵢ = −H g₀ dclock(i) / S,

where H = 1/19², g₀ = χref²(1−Stage2.slope) and S is the positive sine of the ambient matter rotation. This is an exterior identity. The algebraic split can use any reference phase at the pole. For W = χ × Ψ remove i n Ω W from its first variation on layer n, where i here denotes the imaginary unit. Call the resulting current derivative Rₙ. The removed term gives n times a link sum Uₙ using the real overlap of neighboring W values and their difference in Ω. A spatially common rotation cancels exactly, regardless of its growth. The equations give

    J′ₙ = Rₙ + n Uₙ
    g · material = P [Uₑ + (Rₑ − Rₐ + a(Uₑ − Uₐ)) / N]
    a = m+1,   e = m+N+1.

Theorem aligned keeps the actual mass scale. The term involving a cannot be dropped when the start moves. This decomposition imposes no phase following on the wave. The projected response R can cancel the apparent growth. The remaining physical estimate is the signed combination above for a localized probe, with escaping charge and observer corrections controlled, together with the matching optical response. No bound on that combination for the required windows has been established.

## Verification

The two checkers extend the earlier directed current functional by one substitution of the same planar v40.5 rows. At zero source the reverse derivative coefficients are enclosed using the archived root. The two new integer harmonic tests are J′₂ − J′₆ > 0 and 2 J′₆ − 5 J′₂ > 0. Both use the previous witness verifier with division by 16 and outward rounding. The reference start is cross-checked independently by the full directed-link forward product rule with a nonsymmetric source direction and a rejected sign reversal. No trajectory was simulated.

Lean proves the implications from the interval sign hypotheses. The archived root and coefficient bounds remain external to Lean. Run `python -B check_reversal.py <Metric-archive>` and `python -B check_reversal_direction.py <Metric-archive>` with the [same archive](METRIC_TRANSFER.md). Use `python -X utf8 verify.py --old`, `python -X utf8 check_pins.py` for Lean and dependencies.
