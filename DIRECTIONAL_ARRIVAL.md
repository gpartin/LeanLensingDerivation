# Which part of the pulse remembers the incoming direction?

**The first direction-sensitive trace crosses both receiver planes. It is nonzero at every finite resolution and fades exponentially along that path.** We also reduced the full station comparison to one weighted sum of later forces. The value of that sum is open.

The [paired launch](TRANSMISSION_MARKER.md) uses the v40.5 native χ–Ψ update and the same populated history on both sides of the comparison. The control flips only the spatial phase of the incoming Maxwell wave. Both runs evolve freely. The forward run at zero source remains the original [measurement](RECIPROCAL_SIGNAL.md). The control measures sensitivity to direction. The model gives us no label that follows a particular unit of energy after it exchanges with the background.

## 1. Where the first difference appears

A lattice site stores complex vectors χ and Ψ. The subscript 0 below means the first transverse component and 2 means the axial component. Depth is a site label equal to the sum of two lattice coordinates. An update can reach two depth units along a single diagonal bond.

Use resolution n ≥ 1 and receiver label m = n or 2n. Keep two readings distinct.

| Location | Sample | Result |
| --- | --- | --- |
| Station at depth 2m | m+1 | Both launches give identical fields through this sample, including a nonzero first flash in the zero-source run. |
| Central site at depth 2m+1 | m+2 | The link from depth 2m−1 crosses the station plane. The direction-sensitive difference arrives here and is nonzero. |
| Station at depth 2m | m+2 to 76n+1 | The full directional response depends on the later force sum below. |

The first row uses [firstBlind](LightDeflection/MarkerMatch.lean). The second location is the extra site included in the [actual crossing meter](LightDeflection/BudgetMeter.lean). Its field difference alone does not tell us the sign of the meter's energy flow.

## 2. What moves down the diagonal

Let k count steps after the previously proved [first link](LightDeflection/MarkerBond.lean). At depth 2k+1 and sample k+2, write x and y for forward minus reversed χ₀ and Ψ₀. At the next site all the other neighbors still agree between the two launches. The two axial components at first directional arrival agree between the runs as well. That removes several nonlinear terms from the difference without linearizing either run.

[PairRim](LightDeflection/PairRim.lean) bounds the axial χ magnitude at these sites strictly between 12 and 18. The undisturbed background gives 14 to 16. Only neighbors at smaller depth can change the axial value at that step. Their combined C19 weight is 9, and the change is at most (2/361) · 9 · 35 < 2. This estimate applies at first contact.

[PairDiagonal](LightDeflection/PairDiagonal.lean) gives the exact update. At the departure site use p = Ψ₂ and c = χ₂. At the receiving site use u = Ψ₂ and v = χ₂ just before the update. A star denotes complex conjugation. Write g = 2/361 and W for the difference of the relevant χ–Ψ area component.

    W = p x − c y
    x_next = g (x + u* W / 361)
    y_next = −g v* W / 361

The first term sends χ directly to the next site. The other terms allow the two fields to transfer the difference between them. The calculation uses the native [one-bond identity](LightDeflection/Edge.lean).

## 3. A finite difference with a vanishing limit

Let Dₖ = |x| + |y| at this arrival. This is an amplitude difference. [PairStep](LightDeflection/PairStep.lean) proves both inequalities for every k under the existing populated background bounds, with no assumption about the relative phases of x and y.

    Dₖ / 2500 ≤ Dₖ₊₁ ≤ Dₖ / 26

The constants are conservative bounds. They are not fitted attenuation rates. [PairFade](LightDeflection/PairFade.lean) combines them with the exact initial difference. At both receiver crossings

    D₀ = (4/361) |sin(1/n)|
    0 < Dₘ
    n Dₘ ≤ (4/361) (1/26)ᵐ → 0.

In the zero-source control, the [uniform axial matter value](LightDeflection/OccupiedLaunch.lean) and the existing [phase inequality](LightDeflection/TipAlgebra.lean) also give

    |yₖ| ≤ |xₖ|,     |xₖ|² > 0
    Re(xₖ₊₁ conjugate(xₖ)) ≥ (3/722) |xₖ|².

Successive differences therefore point less than a quarter turn apart. Many small turns can accumulate. This local result establishes neither a common phase for the whole recording nor the sign of gravitational bending.

## 4. One sum for the entire station measurement

Now return to the station itself. Set N = 76n and w = exp(iθ), with θ the incident Maxwell phase advance per update. Let Xⱼ be the station χ₀ sample and let fⱼ be the [actual drive](LightDeflection/MarkerDrive.lean) evaluated on the coupled fields at sample j+1.

    fⱼ = Xⱼ₊₂ − (w + conjugate(w)) Xⱼ₊₁ + Xⱼ

Subtract the reversed drive from the forward drive to get δⱼ. [PairEnd](LightDeflection/PairEnd.lean) proves δⱼ = 0 for j < m. It also reconstructs the final reading from the earlier forces using [slipTrack](LightDeflection/CycleDrive.lean). This keeps the endpoint exactly, even if the pulse is still arriving.

[PairWeights](LightDeflection/PairWeights.lean) rearranges the finite sums. The difference of the previous two corrected force sums is exactly

    S = Σ[j=m,…,N−1] Cⱼ δⱼ
    Cⱼ = w^(j+2) Σ[r=1,…,N−j] (1 − w^(2r))
    |Cⱼ| ≤ 2(N−j).

An early force has more time to affect the reading than a late force. The complex signs retain cancellation. Summing only magnitudes gives an upper bound.

Let G be the squared difference of the two frequency-matched station readings divided by the corresponding unobstructed difference power. For m = dn, d = 1 or 2, write h = 1/19 and ω for the incident frequency scale. The exact limiting test is

    G → a    if and only if    |S|² → (152 hω)² · 4 sin²(2d) · a.

In particular, if Σ 2(N−j)|δⱼ| tends to zero then G tends to zero. A positive upper bound cannot prove survival. The forward station intensity and both signed flows still require [their own checks](LightDeflection/MarkerFlow.lean).

## Measurement limits

Evaluate the terms from j = m onward, beginning at the actual station. Keep the complex signs when combining the direct χ spring and the χ–Ψ area force. The first trace on the crossing link is too small on its own. How much of the full response persists, and whether it moves forward, remain open.

A count of updates between lattice sites is not an internal observer's measured speed. The control still has to supply a reproducible propagation measurement before comparing the escaping light response with the independent slow-matter calibration. No value for their ratio, including 4, follows from this result. No simulations, new dependencies or changes to the calculation.
