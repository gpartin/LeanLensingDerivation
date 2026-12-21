# Stage 14q · Bounding the neighboring forces and χ–Ψ work together

**Result.** The two available field layers give a bound on the combined correction at the third update. The same method bounds every later update. A single inequality on the accumulated field magnitudes suffices for an inward running total with a strictly inward finite limit. Its verification for the prepared pulse is open.

Think of several neighbors pulling on the same site. If two pulls cancel, adding their magnitudes separately counts an effect that the site never feels. Here we keep the signs, collect all contributions that multiply the same local motion, then estimate what is left. We also compare the two mirror images of those fields so a perfectly symmetric pulse costs zero in the estimate.

All results below are in `LightDeflection.Dynamic.Links.Collective`. They use the [V1 preparation and fixed detector](LEANPOOL.md) and the [two-layer force identities](THIRD_UPDATE.md). Positive means outward. The observable measures component-0 work on six fixed sites. The far-field direction of a transmitted pulse requires a separate argument.

## The bound at the third update

Let X be the magnitude of the early inward difference and Y its direct χ part. For the isolated-tip preparation at lateral offset at least two and sufficiently weak positive source, X > 0 and 0.55 X < Y < 0.95 X. At the third update write D for the projected change in direct χ transfer and M for the mixed work from χ and Ψ. B is the small outward contribution from the three direct mirror exchanges identified in Stage 14p. R denotes everything else in that correction.

    D + M = B + R
    third reading = −2Y + D + M
    running total after three updates = −X − 2Y + D + M

The bound C below is computed with α = 0. [CollectiveBound](LightDeflection/CollectiveBound.lean) proves

    |D + M| ≤ C
    −C − B ≤ R ≤ C − B

B is already included in C's target. Charging it a second time would spoil the comparison. The strict lower bound on Y gives two sufficient tests.

| Field estimate | Guaranteed sign |
| --- | --- |
| C ≤ 1.1 X | The third reading itself is strictly inward. |
| C ≤ 2.1 X | The running total through the third reading is strictly inward. |

Failure of either test leaves the corresponding sign undecided. No value for C/X is assumed or reported as measured.

## Computing C from two layers

Use a for the old layer and x for the current layer. At the third update these are layers 2 and 3. For a link from receiver i to neighbor k, let w be its stencil weight, ℓ its signed sideways step, and W the vector product χ ∧ Ψ on layer x. The operator adj is the conjugate action used in the original forces. The displayed components are component 0 after vector operations.

    u = −adj(Ψ(i), W(k)) / 361
    v =  adj(χ(i), W(k)) / 361
    z = Fχ(i)/361 + 2α [χₓ(i) − χₐ(i)] + μ χₓ(i)
    pull rows   = [χₓ(k) + β u,  u,  v]
    motion rows = [z,  δχ(i) − β z,  δΨ(i)]

Fχ is the full regulator acceleration including the on-site and neighboring terms. For either field f, δf = 2(fₓ − fₐ) + Ff/361 is the centered displacement from Stage 14p. The three real numbers α, β and μ are bookkeeping choices. They introduce no new parameter in the governing equations.

* α = 0 isolates D + M. Setting α = 1 includes the direct half-link contribution and gives the entire reading at that tick.
* Changing β moves the same term between the first two rows with opposite signs. The work stays unchanged.
* μ adds a common real multiple of the current χ to the first motion row. Its contributions at the two ends cancel because the real part of the complex inner product is symmetric. A spatially varying multiple has no such general cancellation.

[SiteForces](LightDeflection/SiteForces.lean) assigns the three pull rows weighted by ℓw/2 to site i. It assigns the reversed pull rows weighted by −ℓw/2 to k. Sum these over the original detector links before taking any magnitude. Call the resulting array L, indexed by row and site on the screen and its neighbors. V is the array of motion rows there. The real inner product of L and V gives the joint work. [ScreenForm](LightDeflection/ScreenForm.lean) proves that identity and its reversal under reflection.

Let L′ and V′ be the same arrays formed from the reflected fields on the same detector. Reflection reindexes the same history. For an array, ‖·‖ is the square root of the sum of squared complex magnitudes over all rows and sites. [MirrorNorm](LightDeflection/MirrorNorm.lean) reuses the scaled dot-product and scale optimization results to give

    C = [‖L − L′‖ ‖V + V′‖ + ‖L + L′‖ ‖V − V′‖] / 4

The factor four comes from subtracting the reflected reading and expanding the sums and differences. When both arrays are unchanged by reflection, C vanishes. The estimate includes mixed and direct forces together. It can still lose cancellations when taking norms.

## Sufficient tests for the whole pulse

Index zero denotes the third update. Use α = 0 there and α = 1 thereafter. Let Cₙ denote the corresponding bound. β and μ can be chosen separately at each update. [PulseBudget](LightDeflection/PulseBudget.lean) proves that for every N ≥ 1,

    |running reading after N+2 updates + X + 2Y| ≤ Σ Cₙ     (0 ≤ n < N)

If every partial sum on the right is at most 2.1 X, the readings accumulated from cutoff two onward remain strictly inward and converge to a strictly inward limit. The proof derives convergence because the nonnegative partial sums are bounded. It requires no assumed decay rate.

[PulsePower](LightDeflection/PulsePower.lean) gives a test using just two sums computed from the field arrays. Use the same range of ticks and row choices in both.

    E_N = Σ [‖L − L′‖² + ‖V − V′‖²]
    A_N = Σ [‖L + L′‖² + ‖V + V′‖²]
    4 Σ Cₙ ≤ √(E_N A_N)

Consequently **25 E_N A_N ≤ 1764 X² at every cutoff** suffices. E_N measures the mismatch and A_N measures the common activity in these arrays. Neither is the total physical energy. This squared test is more conservative than summing Cₙ directly.

[CollectivePassage](LightDeflection/CollectivePassage.lean) also intersects the new signed interval with the earlier mirror-overlap bound at every tick. That intersection can only narrow the old interval. It allows an alternative proof when the signed upper sums converge and remain below a common bound strictly smaller than X, and the lower sums have a finite floor. This route can keep cancellations between successive readings.

## What happens for weak sources?

For the symmetric two-site launch, [ForceSlope](LightDeflection/ForceSlope.lean) and [NativeCap](LightDeflection/NativeCap.lean) derive the limit of Cₙ/s for each fixed tick as the positive source strength s tends to zero. The coefficient uses the derivatives of the two mirror differences at zero and the two sums at zero. Dividing this coefficient by the positive early slope gives the limit of Cₙ/X. A finite limit alone gives no comparison with 1.1 or 2.1.

[CollectiveTail](LightDeflection/CollectiveTail.lean) separates the first K terms from all later ones. If the first K coefficients plus a uniform upper bound T on the remaining sums divided by s are strictly below 2.1 times the early slope, the full-pulse test passes for sufficiently weak positive sources. If a fixed prefix of coefficients already exceeds that threshold, weakening the source cannot rescue that particular test with those choices of rows. This would say nothing decisive about the physical sign.

**Follow-up.** [Stage 14r](SIGNED_RESPONSE.md) rules out this norm test for one launch and computes a signed prefix. Control of the later work uniformly in the cutoff remains open. Pointwise differentiability at every fixed tick does not justify exchanging an infinite time limit with a weak-source limit. No simulation or prescribed geodesic enters these results.
