# Which part of the early response points inward?

[Source gradient proof](LightDeflection/PulseGradient.lean) · [Error bounds](LightDeflection/PulseBounds.lean) · [Six-pair reduction](PULSE_SOURCE.md)

**One additional contribution is strictly inward. The total sign is still open.** The contribution comes from combining the unequal forward readings with the part of the far detector response already isolated in [PulseOverlap](LightDeflection/PulseOverlap.lean). Other interactions at both detectors still contribute to the final angle.

The result applies to the populated two-site Maxwell launch with positive lateral offset and D + 6 < 0. It uses the native v40.5 complex χ and Ψ updates, the V3.7 action and the 1/19 tick. The sign concerns the source derivative at zero for the early three-update record at D + 5 and D + 6. No trajectories were simulated.

## Why a second mirror helps

The original [source ordering proof](LightDeflection/GreenOrder.lean) shows that the source is stronger on the closer side of the beam. Write G for the kernel at a site minus the kernel at its lateral mirror. The new theorem upstream proves

    G(one diagonal step behind i) ≤ G(i)

for negative-depth sites on the source-facing side. It allows equality. The new reflection is across the depth plane halfway between those sites. Comparing G with its depth reflection makes the change in contrast the quantity that satisfies the C19 source equation. The reflected pole is outside the comparison region. At a negative minimum every neighbor would have to share that minimum. The long forward diagonal would give a deeper minimum, contradicting the choice of the deepest minimizing site. Kernel decay ensures that a negative minimum, if present, can be reached on a finite set.

The proof transfers this ordering to the mirrored population derivative, then reuses the phase projection and both orders of the two-step paths. The older source estimate used a loose bound on how much larger the rear contrast could be. The new estimate uses the ordering itself.

## The signed comparison

Let O be the strictly negative early moment PulseSlice.old. Let R be the near-to-far control ratio, already proved greater than nine. Theorems signalBounds and signedFar put the incident phase projection I and the known part F of the far numerator in the intervals

    0.2 O ≤ I ≤ 0.0108 O
    0.025 O ≤ F ≤ 0.00058 O

For the full six-pair response S, theorems actual and inwardPart give

    S = B + P + U
    B = PulseOverlap.balance at 9
    P = (R − 9)(−F)
    U = PulseOverlap.remainder
    4.51 O ≤ B < 0.009 O < 0
    0 < 0.00058 (R − 9)(−O) ≤ P ≤ 0.025 (R − 9)(−O)

The factors are rational bounds in the normalization of the original detector numerators. They are neither bending angles nor percentages of the total effect. P is an effect of detector normalization on a known response. It does not constitute a new force. U includes the third-depth bond response, the middle band's weighted derivative and the transverse product from the fifth depth. By the [original angular identity](LightDeflection/PulseInteractions.lean), inward bending requires U > −B − P. Theorem netRange applies the existing absolute estimate of U. No proof here establishes which side of this inequality the actual launch occupies.

## Independent error control for the full response

The [previous result](LightDeflection/PulseSource.lean) expressed S as a sum of signed corrections xᵢ with nonnegative weights wᵢ of strictly positive total mass. On the finite reflected region the equation for the corrections is Aᵀ x = c, where c contains the source coefficients of all six pairs. Bond reversal and the lateral reflection imply Aᵀ = A.

For a site at depth z, define H = [361 − (z − D + 1)²]/4. The support of the tandem and its nine stencil expansions gives the radius 19 in this formula. It is a bound in lattice labels. The [depth weights](LightDeflection/DepthFlux.lean) give 18 ≤ H ≤ 361/4 on the interior and A H ≥ 1. Theorem certificate proves that for any proposed vector y satisfying |cᵢ − (A y)ᵢ| ≤ r at each interior site,

    |S − Σᵢ wᵢ yᵢ| ≤ r Σᵢ wᵢ Hᵢ.

Theorem enclosed gives an explicit family of such error bounds. With M = I − A/8, use the finite polynomial yₙ = (I + M + … + Mⁿ⁻¹)c/8, with y₀ = 0. Its measurement error is bounded by

    (Σᵢ |cᵢ|) (721/722)ⁿ (Σᵢ wᵢ Hᵢ).

The exponent counts powers of a static matrix. No physical time steps or field simulations are involved. The bound tends to zero. Theorems positiveIff, negativeIff and nullIff distinguish the exact sign by whether a finite interval clears zero, or every interval contains it. These are statements about the mathematical bounds. No particular finite polynomial has been shown to clear zero for the specified launch.

The unresolved task is to verify a signed estimate on the actual coefficients strong enough to separate the interval from zero, or prove exact cancellation. Even a sign for this early record would leave the full encounter and independent matter calibration open.
