# Is the mixed wave falling inward?

[Charge reversal](CHARGE_REVERSAL.md) · [Earlier core markers](CORE_SPLIT.md) · [Lean proof](LightDeflection/CoreFit.lean) · [Integer bounds](check_core_fit.py) · [Independent check](check_core_fit_direction.py)

**The charge and the shape of the matter wave give opposite acceleration signs over readings 1, 3 and 5.** The signed charge suggests an inward acceleration. The best sideways shift of the matter profile gives an outward acceleration. The difference survives either choice of adjacent charge reading and every fixed interpolation between them.

This rules out using the charge recovery alone as evidence of inward acceleration of a localized electron. It also rules out a particular explanation of the early measurements by a steady inward acceleration plus a wobble that repeats every two ticks. Longer oscillations, launch effects and the response after the initial disturbance remain open.

## What is tracked

Take the same 9 × 3 × 3 mixed traveler in the populated v40.5 point history. At each field layer compare the launch with its source-free control at that layer. The method uses the transverse matter intensity |Ψ₀|² from CoreSplit. It includes the entire causal support. χ evolves through the coupled equations. No coincidence of the χ and Ψ peaks is assumed.

For each fixed integer impact label B ≥ 50 and each of the 53 independent start offsets, the following weak-source signs apply. The intervals of sufficiently weak positive source strength can differ. Inward means a change toward the source relative to the control.

| Field layers | Fitted shift, acceleration sign | Intensity center, acceleration sign |
|---|---|---|
| 1, 3, 5 | Outward | Outward |
| 2, 4, 6 | Outward | Outward |
| 4, 5, 6 | Inward | Inward |

These are overlapping windows in each launch. They do not form 53 ticks of a single trajectory. The last row compares two one-tick distances, the first two rows compare two two-tick distances. An outward acceleration does not imply an outward position. For example the fit is inward of the control at layer 6.

## Separating the shift from changes in shape

Imagine laying the free profile over the perturbed one and sliding it a small distance sideways. The number we measure is the slide that minimizes the remaining squared mismatch. Each layer gets its own control profile, so the control can drift and change shape. This is a diagnostic of translation. An asymmetric internal change that resembles a shift can still affect it.

Let f be the control intensity, x the source-induced change, and e = (0,−1,1) one inward step. Extend the control by zero. Use the union of its causal support and both shifted supports, including the two exterior edges. With sums over this region set

    D(i) = [f(i−e) − f(i+e)] / 2
    u = Σ D(i) x(i) / Σ D(i)²
    r(i) = x(i) − u D(i).

D is the centered first-order translation of the profile. The nonlinear field equations are unchanged. For a positive denominator, u uniquely minimizes the sum of squared residuals. The residual has zero projection on D. Uniform brightening or dimming has zero effect on u. The sum of D is zero and its first moment equals the total intensity. These identities fix the units independently of the measured acceleration.

For a reflection-symmetric control the centered moment is zero. Its derivative therefore has exactly two pieces,

    intensity center response = shift response + first moment of r′ / total control intensity.

The second piece points inward on layer 5 and outward on layer 6. It opposes the fitted shift on each of these two layers. The fit counts a shift-like component only. It does not attribute a permanent identity to a particular peak or exclude radiation.

## Which charge reading goes with the field?

The signed charge is a two-layer quantity. At field layer j the adjacent charge links are j−1 and j. The existing recovery theorem gives a positive second difference for links 0, 2, 4 and also for links 1, 3, 5. By linearity any common interpolation weight between zero and one gives the same sign. The fitted shift has negative second difference at fields 1, 3, 5. Theorem opposite proves that the discrepancy exceeds the full positive charge reading. The residual cannot safely be neglected in that early window.

For a moving measurement region, movingWindow and matched give an exact accounting. Subtract the measured shift from the charge position. What remains is the change in the charge moment relative to the moving profile, split over the interior and exterior of the region. All terms use the conserved excess charge. Both regions may move between observations. A small amount of remote charge can carry a substantial moment. The calculation does not yet determine how much of the discrepancy is internal and how much is outgoing.

## What survives averaging?

For a position sequence X starting at m and a positive block length N, form

    Δ = X(m+2N) − 2 X(m+N) + X(m).

This subtracts the distance covered in the first block from the distance covered in the second. Constant drift and any position change with the same value at the three endpoints cancel. Theorem blocks identifies Δ with a triangular sum of the actual centered accelerations times the squared native time step. Consequently a negative Δ cannot come from nonnegative acceleration plus an exactly N-periodic oscillation. It does not exclude a slower oscillation.

In the coordinate chart a diagonal step counts twice. With h = 1/19, the full-chart block acceleration is 2Δ/(Nh)². If each endpoint has a position error bounded by E, the maximum error in the physical response after multiplication by the full conversion weight W is

    8 |W| E / (Nh)².

This is a bound on the weak position responses when applied to the derivative. It cannot be inferred from bounded unperturbed positions. Theorem sameLimit proves equality of the two limiting block responses if that weighted error vanishes. It does not assume that block averaging gives the same result as the post-transient measurement. A fixed number of early layers cannot establish this equivalence.

**Remaining requirement.** Bound the displacement-like part of internal changes and the omitted charge moment on the same localized Ψ–χ history over growing post-transient windows. Establish an inward response above that error after conversion and refinement. The finite signs alone establish neither sustained attraction nor repulsion.

## Reproduction

Run `python -B check_core_fit.py <Metric-archive>` and `python -B check_core_fit_direction.py <Metric-archive>` with the [pinned traveler archive](METRIC_TRANSFER.md). The external checker reuses the planar field expressions and harmonic witness verifier. It differentiates the finite expressions at zero source. It does not evolve a trial trajectory at a selected strength. A second calculation uses the full support and forward product rule with a nonsymmetric direction at offset zero. It checks both observables at all five nontrivial layers and rejects four reversed inequalities.

The Lean theorems prove implications from the finite sign and nonvanishing premises. The archived root and the interval coefficient inequalities are checked externally. Use `python -X utf8 verify.py --old`, `python -X utf8 check_pins.py` for the compiled environment and pinned dependencies.
