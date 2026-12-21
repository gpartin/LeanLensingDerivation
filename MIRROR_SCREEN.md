# Stage 14m · Can the two sides cancel?

## What changed

The [V1 screen](LEANPOOL.md) asks whether a particular six-site measurement stays inward after its first two updates. Imagine that both sides of the screen register the same large oscillation. Subtracting them gives zero. Bounding the size of each side before subtracting can make that oscillation look important.

[ParityTail](LightDeflection/ParityTail.lean) compares the actual history with a copy reflected about the plane through the tip at fixed lateral coordinate. Reflection just exchanges data already present in the same history. It needs neither a second source nor a symmetric solution at positive strength.

The results below are for component 0. The [full downstream plane](TRANSMISSION.md) has a different measurement, including the background subtraction and all three components.

## The exact cancellation

Write q for the complete nonlinear history and r for its reflection. Call the signed sideways work over all six sites at one update T(q), positive outward. Reflection pairs the sites and links, preserves their weights and reverses the sideways sign. Therefore T(r) = −T(q).

Each feed contains a real inner product of a push and a displacement. For a pair (a,b) in r and (c,d) in q, the part that changes one factor at a time is

    P(r,q) = ⟨a−c,d⟩ + ⟨c,b−d⟩.

Use the usual link weights, subtract the reverse feed and sum over the screen. Exchanging the two histories gives

    P(r,q) − P(q,r) = 2[T(r) − T(q)].
    P(q,r) = −P(r,q).
    P(r,q) = −2 T(q).

The first identity follows by expanding the two inner products. The second uses the symmetry of the screen. The product of both differences is unchanged under reflection, so its signed sum cancels. This is exact at each update (`pairedResponse`) and at every cutoff (`noResidual`). It leaves the nonlinear dependence of the fields intact. In the original comparison with the zero-source run the two-factor remainder can still contribute.

## What could undo the early signal?

Let n = 0 label the first update after the initial two. Use Eₙ for the existing squared-change cost comparing r with q, and Rₙ for the reference cost evaluated on q itself. The scaled work bound and the cancellation give

    |Tₙ| ≤ √(Eₙ Rₙ).

If the early total is −A with A > 0, a reversal by update N+2 requires

    Σ (0 ≤ n < N) √(Eₙ Rₙ) ≥ A.

This is a necessary condition. Exceeding the bound does not force reversal. A finite sum of these square roots over all n suffices for convergence. Neither factor has to be summed separately in this test. For the sign, we can ignore every later inward contribution and charge only max(Tₙ,0) against A. That test is sufficient and can still overestimate the risk of reversal.

## Weak positive sources

[OutwardRate](LightDeflection/OutwardRate.lean) specializes to the original two-site launch with lateral offset at least two. Reflection symmetry at zero strength gives Tₙ(0) = 0 at every later update. The existing smoothness theorem gives the derivative dₙ = Tₙ′(0) at every fixed n.

Suppose a summable sequence Bₙ bounds max(Tₙ(s)/s,0) for every n throughout **one common interval** of sufficiently small positive strengths s. The outward total divided by s then tends to Σ max(dₙ,0). The size of Σ Bₙ itself need not be smaller than the early margin.

* If Σ max(dₙ,0) is strictly below the initial gain per unit strength, `everySign` proves inward cumulative readings at every cutoff from update two onward, for the same range of sufficiently weak sources.
* If Σ √(Eₙ Rₙ) also converges for each sufficiently weak source, `signedPassage` gives a finite strictly negative limit. This last series can depend on s.

## Remaining work

We have not established the summable outward bound, the strict rate gap or convergence of the overlap sum for the launched history. The next target is to estimate the difference of the two reflected feeds after release, keeping the signed terms together before applying absolute values. A common oscillation can interact with an asymmetric one. The proof only eliminates the product of two reflection differences.

This extension does not compute an outgoing angle or establish a coefficient of four. It leaves the submitted V1 proof unchanged.
