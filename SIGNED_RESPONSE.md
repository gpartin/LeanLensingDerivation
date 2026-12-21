# Stage 14r · The signed response survives the collective test's failure

**Follow-up.** [Stage 14s](OUTWARD_TAIL.md) resolves the fourteenth reading as inward and finds a reversal of the accumulated reading at update 22 for this example.

**Result for one launch.** The third update adds inward work. The running total remains inward at every cutoff from two through fourteen in the weak-source calculation. Individual readings three through thirteen are inward. The fourteenth reading alone has an unresolved sign. Sustained bending through the entire passage remains open.

This is an analytic first-derivative calculation with an independent integer interval enclosure. Lean checks the general inequalities, finite-cutoff implications and tail criterion. The specific intervals and their translation from the field equations are outside the Lean kernel. The preparation is the project's two-site example with phase π/3 and offset two. No uniformity over other pulses, phases, sources or offsets is implied.

## What the detector sees

Use X > 0 for the magnitude of the source derivative of the first two readings together, about 4.68 × 10⁻¹⁰. This is the quantity called `margin` in Lean. Below, Y, D, M and C refer to the corresponding first-order coefficients of the [Stage 14q quantities](COLLECTIVE_BOUND.md). All entries are divided by X. The large ratios reflect how small X is. They are neither angles nor fractions of the total light energy.

| Third-update quantity | Enclosure in units of X |
| --- | ---: |
| Earlier direct χ contribution Y | [0.6398786, 0.6398787] |
| Direct force change D | [−3.18672, −3.18670] |
| Mixed χ–Ψ work M | [−2.99473, −2.99471] |
| Combined correction D + M | [−6.18144, −6.18142] |
| Third reading D + M − 2Y | [−7.46120, −7.46118] |
| Running total including the initial −X | [−8.46120, −8.46118] |
| Unsigned estimate C at α = β = μ = 0 | [1031.4074, 1031.4079] |
| Contribution retained as a floor for every choice | [129.3357, 129.3359] |

The old sufficient test needs C/X ≤ 2.1 for the running total. The unchanged rows alone exceed 129. No retuning of the rows can make this test work for sufficiently weak positive sources. Both signed terms reinforce the early inward signal. The small outward exchange from Stage 14p is already in D.

### Later cutoffs

The following integer endpoints are rounded outward. Each signed reading and running total is again a derivative in units of X.

| Update | This reading | Running total |
| ---: | ---: | ---: |
| 4 | [−32, −31] | [−40, −39] |
| 5 | [−129, −128] | [−169, −168] |
| 6 | [−378, −377] | [−546, −545] |
| 7 | [−777, −776] | [−1323, −1321] |
| 8 | [−1332, −1330] | [−2654, −2652] |
| 9 | [−2125, −2117] | [−4778, −4770] |
| 10 | [−3803, −3763] | [−8581, −8533] |
| 11 | [−7271, −7045] | [−15851, −15578] |
| 12 | [−11559, −10427] | [−27409, −26006] |
| 13 | [−17194, −10007] | [−44602, −36013] |
| 14 | [−40018, 4514] | [−84620, −31500] |

At cutoff fourteen the unrounded upper endpoint is below −31500 X. Thus **K = 12 and T = 31500 X** meet the finite part of `signedTail`. What remains is to bound all subsequent partial sums and establish convergence. An interval containing zero for one increment is inconclusive about a reversal.

## Reproduction

From the repository root with Python 3.10 or later, run

```text
python -B analysis/signed_response.py 32 --third
python -B analysis/signed_response.py 128
python -X utf8 check_pins.py
python -X utf8 verify.py
```

The first command checks the third update at phases 0, π/3 and π/2. All three enclose an inward response with magnitude above 7 X. The second computes the table for π/3. The integer 128 controls the polynomial enclosure of the Green function. The last two commands check the dependency pins and the Lean environment separately. See [signed_response.py](analysis/signed_response.py) for the field algebra.

## From the released equations to the readings

[Beam](LightDeflection/Beam.lean), [Packet](LightDeflection/Packet.lean) and [TwoPlanes](LightDeflection/TwoPlanes.lean) give the two-site launch. Use `exampleLaunch` with transverse amplitude 1, axial bias √360, phase e = π/3 and tip j = (0,1,−1). This puts the tip at depth zero and lateral offset two. Its partner is j−(0,1,1). The coordinate of a lattice site relative to j is p. The screen consists of the six p = (0,1,1)+d with d a C19 neighbor of depth one. A positive reading means outward in the convention of [Meter](LightDeflection/Meter.lean).

Use s for source strength. Each expression is a pair of its value and its first derivative at s = 0. Products use (u v)′ = u′v + uv′. Equivalently work modulo s². No value at finite positive strength enters the calculation. Every fixed expression uses a finite set of initial sites by [Crossing](LightDeflection/Crossing.lean). The Green function is enclosed in the final section.

* On the prepared side, both layers are independent of s. The two transverse χ values start at 1 and exp(−2ie). Both acquire the phase exp(−iω) on layer one, with cos ω = 1−λ/722 and λ = 2 Σ w_d [1−cos(e depth(d))]. The positive sine branch follows from e > 0 and the pinned Maxwell dispersion. The remaining sites there are vacuum.
* On the populated side, depth is positive. Neither the point source nor its reflected image lies there. The normalized Laplacian of the profile vanishes. With R = 7565233/500000, w(u) = 3(u−361)⁵/19⁸, h = w′(R²), P₀ = (hR²−w(R²))/[1.5(1−h)] and K = P₀+w(R²), the odd-direction inputs are χ₂ = R−s g and |Ψ₂|² = P₀+2Rh s g modulo s². Use the positive square root on layer zero. Layer one multiplies these amplitudes by the pinned rotation factors at K and |χ₂|²+|Ψ₂|², respectively. The factor at k is 1−k/722 + i√[k(1−k/1444)]/19. The odd Green input g is derived below.
* The component with index 1 stays zero. With χ = (a,0,c), Ψ = (p,0,b), the only active wedge entry is a b−c p. Substitute into [Native](LightDeflection/Native.lean), retaining both axial and transverse forces and the full relaxation term. The exact substitution for the next layer is 2 current − previous + force/361. This is a finite composition of differentiated formulas.
* [SiteForces](LightDeflection/SiteForces.lean) gathers both ends of every link with opposite signs. The code checks the early signed derivative against the independent [WorkOrder](LightDeflection/WorkOrder.lean) and [LinkShares](LightDeflection/LinkShares.lean) formulas, then checks the third work two ways. These checks require overlapping enclosures. They do not replace a formal equivalence proof for the Python expressions.

## Why the unsigned comparison fails

Denote the gathered loads and motions by L and V. Use subscript 0 for their source-off values and a dot for differentiation in the odd direction. In the mirror estimate each difference has derivative twice this odd derivative and each sum starts at twice the source-off value. The factor four cancels in [ForceSlope](LightDeflection/ForceSlope.lean). The bound's first-order coefficient is

    ‖L̇‖ ‖V₀‖ + ‖L₀‖ ‖V̇‖.

The signed derivative instead uses the real pairings

    ⟨L̇, V₀⟩ + ⟨L₀, V̇⟩.

The former allows the largest possible alignment in either direction. The latter keeps the actual alignment. The rows indexed 1 and 2 of L and row 2 of V are independent of α, β and μ. Deleting all other entries can only decrease each norm. This gives a floor for the estimate, **not** a lower bound on the physical work. [RowFloor](LightDeflection/RowFloor.lean) proves this comparison, its weak-source limit and the uniform implication for arbitrary row choices. For the Stage 14q third-update comparison α = 0.

[SignedResponse](LightDeflection/SignedResponse.lean) also gives a simpler obstruction. If the third slope is below −4X, the earlier upper bound Y < 0.95X at weak positive strength forces the absolute correction above 2.1 times the early signal. A large correction in the inward direction can itself defeat a test designed to exclude large corrections of either sign.

## What is required for persistence

[SignedResponse](LightDeflection/SignedResponse.lean) proves that the scaled running reading after N+2 updates tends to

    A_N = −X + Σ_{0 ≤ n < N} Screen.slopeAt(a,e,j,n).

Here the limit is in source strength, with N fixed. Strict negativity through any finite K gives one common positive source interval for those cutoff signs. The individual readings have the corresponding fixed-index limit by [OutwardRate](LightDeflection/OutwardRate.lean).

[SignedTail](LightDeflection/SignedTail.lean) starts the remaining comparison at K, so earlier inward work counts in full. For all sufficiently small s > 0, each partial sum of the **remaining** signed upper bounds must be ≤ T s with T < −A_K. Those upper sums must converge and the corresponding lower sums must have a finite floor. Only T must be uniform in source strength. The theorem reuses the [existing signed bounds](LightDeflection/CollectivePassage.lean) and their convergence proof. A single positive cumulative slope would instead disprove persistence for sufficiently weak positive sources in that preparation.

No such uniform tail control or reversal follows from this finite calculation. The fixed six-site observable is component-0 sideways work. Relating it to the outgoing direction of the full transmitted pulse and extracting a deflection coefficient remain separate problems.

## Independent enclosure of the point-source differences

The prepared pulse is symmetric at zero source. Measure positions p = (x,y,z) from j = (0,1,−1). Reflection about lateral coordinate 2 swaps y and z in these coordinates. The signed reading changes sign under this reflection by [ParityTail](LightDeflection/ParityTail.lean). Linearity of its derivative therefore removes every even input. The same half-difference is exactly the direction required in both mirror differences of the norm bound. Only

    g(p) = [G(x,y+1,z−1) − G(x,z+1,y−1)] / 2

is needed. G is the infinite C19 kernel used by Stage 2. For torus angles q write a, b, c for their cosines. The unnormalized stencil has symbol

    L = 24 − 4(a+b+c+ab+ac+bc).

Thus G has Fourier multiplier 6/L. The factor six comes from `normalizedWeight`. The face terms give an integrable inverse-square singularity in three dimensions. The Fourier coefficients decay by the Riemann–Lebesgue lemma and applying the normalized stencil gives one unit at the origin. This identifies the same decaying solution as `c19_slice_kernel_fundamental` and the kernel decay result. Their difference would be a decaying harmonic function. A positive maximum or negative minimum would propagate to every neighbor, contradicting decay.

### Exact polynomial part

Angle brackets denote a normalized torus mean. Put u = L/32, in [0,1] by checking the vertices of the cosine cube since L is affine separately in each cosine. Write u = sin² θ. For dyadic m use

    r_m = [sin(mθ)/(m sin θ)]⁴,     r = r_m r_(m/2),     P = (1−r)/u.
    6/L = 6P/32 + 6r/L.

The continuous value of r at zero is one. Doubling θ replaces u by 4u(1−u) and contributes (1−u)² to the product for r_m. Thus r has degree 3m−4 in u, and P is a polynomial one degree lower. Use 4m equally spaced angles shifted by half a spacing in each coordinate. Every nonconstant Fourier mode of coordinate degree below 4m sums to zero by the finite geometric series. The degree check includes the largest requested offset. This gives exact polynomial integration for P times the Fourier factors, ⟨r⟩ and ⟨S r⟩ below. The singular part is bounded separately.

[green_bounds.py](analysis/green_bounds.py) uses integer intervals with denominator 2¹¹². Half angles use integer square roots. Sums and the separable cosine transform use arbitrary-size integers. In the transform, replacing the polynomial and three cosines by their lower endpoints costs at most the width of P plus three times the maximum cosine width times an upper bound on |P|, by telescoping and |cos| ≤ 1. Symmetry in each coordinate eliminates sine terms in this transform.

### Remainder with a known direction

Put Uᵢ = 1−cos qᵢ, S = Σ Uᵢ, H = Σ_{i<k} UᵢUₖ, d = y−z, w = (q₁−q₂)/2, and t = xq₀ + (y+z)(q₁+q₂)/2. For d = 0 the answer vanishes. Otherwise exchange q₁ and q₂ in half the integral. The numerator for g becomes

    −cos(t) sin(2w) sin(dw) = −2d sin²(w) A,
    A = cos(t) cos(w) sin(dw)/(d sin w).

The finite geometric series writes A as the average of cos(t + (σ+k)w), where σ is ±1 and k ranges from 1−|d| to |d|−1 in steps of two. Each angle has integer coordinate coefficients n. Telescoping unit complex factors and applying Cauchy gives 1−cos(n·q) ≤ ‖n‖² S. The mean square of k is (d²−1)/3. Hence

    0 ≤ 1−A ≤ T S/6,      T = 6x² + 3(y+z)² + d² + 2.

In any integral against a symmetric weight such as r or Sr, averaging the signs and permutations of the angles replaces sin²(w)/L by

    (2S−H)/(6L) = 1/36 − H/(18L).

Since H ≤ S²/3 and L = 12S−4H ≥ 4S, the replacement differs from 1/36 by at most S/216. Combining both errors puts the remaining contribution to g at

    −d ⟨r⟩/3 + sign(d) ε,     0 ≤ ε ≤ 2|d|(1+T) ⟨S r⟩/36.

This is the error interval added to the polynomial difference. There is no box boundary, finite-strength trial, time extrapolation or sampled derivative.
