# Do the interactions overcome the negative part?

[Lean source](LightDeflection/PulseSource.lean) · [Prior comparison](PULSE_RATIO.md)

**The sign for a positive lateral offset remains open.** The calculation now combines the interactions from each original source site before taking bounds. Lean proves that the complete response is a sum of signed values with nonnegative weights and strictly positive total weight. It also proves exactly which interior terms can be removed from the sum.

This is the same populated Maxwell tandem launch and early three-update reading. The planes are D + 5 and D + 6 with D + 6 < 0. The action is V3.7, the equations are Paper 45 v40.5 and the centered tick is 1/19. No new launch, fitted parameter, geodesic law or simulation enters the argument.

## Compare the effects at their common source

Write B for PulseOverlap.balance at 9, E for PulseRatio.residualNine, R for the ratio of the forward readings and F for the far lateral numerator. The earlier proof gives R > 9 and B < 0 for positive lateral offset. Exactly the quantity at issue is

    S = E − (R − 9) F − (−B).

The six-pair angular slope is inward precisely when S > 0. The theorem excess rewrites S as a sum over one side of the beam. Each coefficient includes all paths, both receivers, the two prepared layers and the source derivative of the complex fields. Contributions from a shared input are combined with their signs intact.

    S = Σᵢ [K(i) − K(mirror i)] cᵢ

Here K is the original C19 source kernel. Every kernel difference in this sum is strictly positive by [the Green ordering proof](LightDeflection/GreenOrder.lean). The coefficient cᵢ is the linear response to a unit coordinate in the derivative of the prepared profile. These coordinates form a basis for the derivative at a single fixed control history.

The preparation uses the normalized lattice Laplacian L. For any scalar direction v its population derivative includes 12 L(v)/19. At v = K, the fundamental solution identity restores the [point-source correction](LightDeflection/SourceSlope.lean). Theorems physical and original recover the existing [native tangent and six-pair test](LightDeflection/PulseInteractions.lean). The linearity is in the first derivative only. The background and the nonlinear forces remain the original ones.

## How the interior cancels

Use the sites reached within eight stencil expansions of the original tandem on the source-facing side. The ninth expansion supplies a boundary shell. These are dependency bounds in lattice coordinates. They do not specify physical distances. The theorem outside proves that a coefficient cᵢ on the outer shell is exactly zero.

For every interior site, subtract the reflected C19 source equation times an unknown real number xᵢ. Choose x to cancel every interior coefficient simultaneously. In matrix form the equation is

    Aᵀ x = c

A is the C19 Laplacian on the interior with odd reflection at the beam axis and zero extension beyond the region. A maximum argument proves uniqueness. A nonzero maximum in absolute value would have to continue to the next diagonal site at greater depth, contradicting the choice of the deepest maximizer. Finite-dimensional linear algebra then gives existence for the transpose. The value x is fixed by the equations, with no adjustable coefficients.

The terms transferred to the boundary survive, as does x at the origin when the origin is inside the region. Theorem offPole removes that term only when the origin lies outside. This cancellation is an algebraic identity. The interior fields still affect x.

## What now controls the sign?

Combining the previous steps gives the following exact statements in allTerms, weightNonneg and positiveMass.

    S = Σᵢ wᵢ xᵢ
    wᵢ ≥ 0
    Σᵢ wᵢ > 0

Each weight consists of a unit contribution at the origin, if present, and the source contrast on the outer shell multiplied by the strength of the crossing bonds. Thus only the pole and sites connected to the shell can contribute directly.

Theorem bracket places S divided by the total weight between the smallest and largest x values on contributing sites. Theorem inwardWitness proves that inward bending requires a strictly positive x at one of those sites. A single positive value would be insufficient if the other values have the opposite sign. The theorem inward is a sufficient test with explicit assumptions on the boundary and pole. Its assumptions have not been proved for this launch.

The unresolved quantity is the signed response x induced by the actual χ–Ψ coefficients on this boundary and at the pole. The sign of the weights cannot settle it. Even a positive early sum would leave the whole-passage measurement and matter calibration open. No conclusion about Einstein's coefficient follows.
