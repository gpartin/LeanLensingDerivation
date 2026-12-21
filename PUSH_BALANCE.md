# Which part of the measured response comes from the launch?

**The initial push affects the measured response even after subtraction of free motion.** The [Lean proof](LightDeflection/PushBalance.lean) quantifies the effect and shows how to cancel it. It leaves positive post-transient acceleration and the match to light open. It gives no evidence that gravity repels matter.

[Accumulated currents](PASSAGE_RULES.md) · [Resting release](RELEASE_SCALE.md)

## Two contributions with different signs

Use the same two-site preparation as before, with the same drive in the source and control shots. The real drive v points inward when positive. It sets an initial phase shift. The source-free first speed in the earlier half-label coordinate is mobility(a) times v, by [freeSpeed](LightDeflection/PushMotion.lean). The transverse amplitude a, the drive v and the source strength s are separate quantities. We differentiate in s at zero, holding a and v fixed.

D is the weak response of the background clock. The inner site j has a larger D than its outer neighbor i. Write F = fallScale(a) and C and S for the zero-source cosine and positive sine from [MassScale](LightDeflection/MassScale.lean). In the full inward coordinate the initial derivative is exactly

    A₁(v) = 2 F [D(j) − D(i)] − v F (C/S) [D(i) + D(j)].

The first term measures the difference across the two sites. The second measures how the background changes the response to the same push. Differentiating the actual current together with its charge denominator cancels the two population derivatives. The pitch derivatives remain. The real part of the relative phase has zero first derivative. See `gainAlgebra`, `gainSlope` and `first`.

At any nonzero amplitude the average of A₁(v) and A₁(−v) is strictly positive (`evenPositive`). At fixed v > 0 and j = (0,n,−n), the term containing the sum eventually dominates. More precisely,

    n A₁(v) → −v D₀,     D₀ = (2 F C/S) μ/√2 > 0.

Here μ is the coefficient of the weak clock tail. This uses the previously proved radial limit and cancellation of the adjacent leading terms. It requires no pointwise derivative of a continuum asymptotic expansion. Theorems `opposite` and `firstLimit` concern the initial source-minus-control response. They make no claim about the direction of a later trajectory.

## What survives a longer observation

Take the diagonal refinement used in the release calculation, with n updates and control radius 2n+1 labels. Compare the entire record with the same history after omitting just the first update. The charge center starts at the same radius for these two windows (`radius`, `nextRadius`). Theorem `realize` constructs the two aligned samples from any available optical sample and positive lag. It does not assert the existence of a physically escaping beam.

Let P be the full weighted matter reading `Passage.timed`, Q the reading for the remaining n−1 updates and Tₙ the measured lag. The common reference clock rate is ρ. The exact relation is

    P = Eₙ + (1 − 1/n) Q
    Eₙ = (2n+1)² (Tₙ/ρ)² A₁(v) / n.

For Tₙ → T > 0, Eₙ → E = −4 (T/ρ)² v D₀. This factor of four comes from squaring the diagonal radius. It has no bearing on the Einstein coefficient. If v > 0 and the full reading is nonnegative, then eventually Q must exceed −E/2 > 0 (`laterFloor`). The antecedent is unproved. The exact source of the missing sign is the later change in charge-normalized current, `late`.

For opposite drives the launch contributions average to the resting term exactly. That term tends to zero. If the mean of the two later readings converges, the mean that includes launch has the same limit (`evenWindow`). Separately, E tends to zero as v tends to zero **after** refinement (`slowLimit`). The result applies to this one launch term. It supplies no uniform control of the remaining trajectory.

## What the same light can match

Let B be the signed optical reading from the four planes, including all returning energy. At four, the normalized residuals are B − P and B − Q. Their difference is exactly −Eₙ + Q/n. Thus if Q has a finite limit, the two residuals cannot both go to zero for a fixed nonzero inward drive and positive limiting lag (`gap`, `incompatible`). This comparison deliberately includes one window starting at launch. The comparison requires a later measurement. The result does not exclude four for that measurement.

For the same beam with drives of opposite sign, `requiredOdd` bounds the difference of the later responses after subtracting the known drive contribution by the sum of the two absolute optical residuals. A shared match would have to satisfy this quantitative constraint. Proving it still requires the evolving fields, localization of the moving concentration, a stable common frame and the escaping beam. No launch effect can establish those conditions.

## Reuse and verification

Continues V405-LENSING-PASSAGE-RULES-20261219 on local 330cf96f23d1d8394564776c45533498a5e6c3d8 plus working tree, with unchanged [dependency pins](lake-manifest.json). Checked local and refreshed public discovery. The axial vacuum energy identity and empty-matter current agreement use different backgrounds. The protected tangent response in [BodyCalibration](LightDeflection/BodyCalibration.lean) cannot identify motion of this localized pair. Reused Matter.dynamics, pitchSlope, beatRate, loadContinuous, shortCenter, Release.releaseSlope, adjacentFade, radialFar, Passage.window, recordData, opticalLaw and Ranging.alignSample. No simulations or fitted scales.

Incremental owner audit passed for 569 modules, including 25 new theorems. All 15 dependency pins passed separately.
