# Weak-source onset and the limit of the leading edge

**Result.** For the native two-site launch with positive lateral offset and every sufficiently small positive source strength, the energy centroid measured at the advancing tip is centered at update 1, shifted inward at update 2 and asymptotically straight. Its absolute slope is at most 1/n at every positive update n. This bound also controls the contribution of that entire leading region to a slower cut's slope. The eventual direction of the slower part of the pulse is open.

See [the main theorem](LightDeflection/NativeOnset.lean), [the trailing-region theorem](LightDeflection/TrailingBulk.lean) and [the V2 scope](V2.md). The derivation uses the pinned v40.5 native action, complex χ and Ψ, step 1/19 and the same preparation as [Route B](GLOBAL_MOMENTUM.md). No simulations or interval enclosures enter.

## Reading the result

Imagine drawing a line across the lattice at the furthest depth where a change can have arrived. Count the energy on and beyond the line across the entire width. Now move the line forward at the fastest possible rate. That measurement isolates the leading edge. A second, slower line can also retain the bulk of the pulse.

The energy here belongs to the transverse χ component in which the light was launched. The measurement includes energy stored on links, so a site can count energy while its own transverse field is zero. The early positive result is a shift of this energy centroid. It does not establish a turned ray, a force on a photon or the direction of the complete outgoing Maxwell pulse.

## 1. The combined observable

Let j be the launch tip, s the source strength, n the update index, X the depth relative to j and Y the inward lateral coordinate. Let t be the absolute depth of the cutoff. Write F_X and F_Y for the first moments of the positive time-pair energy E in the retained region. The slope is H = F_Y/F_X. For the selected launch, the depth of j is −2 and its lateral offset is +2. At update 2 the moving tip is at absolute depth +2. This is a single measurement there. Later the moving tip leaves that plane.

[GlobalDecision](LightDeflection/GlobalDecision.lean) identifies the combined excess D_b = F_Y − b F_X, with b a proposed slope. D₀ includes the time-weighted restoring and area impulses, exchange of energy into the polarization and the correction for omitted energy. This calculation retains all of those terms through an exact identity. [ForwardVisibility](LightDeflection/ForwardVisibility.lean) proves F_X > 0 through the tip for every n ≥ 1 in a single weak-source neighborhood.

## 2. Why the sign is determined at update 2

1. [CombinedSlope](LightDeflection/CombinedSlope.lean) uses the vanishing initial drive to prove that the χ component through layer 2 is independent of s. The first time-pair energy moment therefore has zero lateral shift.
2. [ShellRead](LightDeflection/ShellRead.lean) reindexes each of the 18 directed links. For a cut at or beyond the tip, the only site with a possibly nonzero local field at the leading depth is on the axis, where Y = 0. The forward lateral moment reduces to

       F_Y = Σᵢ Y(i) A_t(i) (|xₙ(i)|² + |xₙ₊₁(i)|²)
       A_t(i) = ¼ Σ_{d reaching the retained region from i} w(d).

   Here x is the first component of χ. A_t is nonnegative and unchanged by reflection. The enclosing region contains all active sites. A pair of reflected bonds cancels the additional offset due to placing the energy on the far end. At n = 2 only sites at least two depth units beyond j can contribute. The first sensitive field is x₃.
3. [RaySupport](LightDeflection/RaySupport.lean) and [TwoHop](LightDeflection/TwoHop.lean) factor each contributing off-axis x₃ into the common launch amplitude and a sum over two-step paths. Each term has the product of its two C19 weights and the coupling factor

       1 + conjugate(pᵢ) pₖ / 361.

   The amplitudes pᵢ and pₖ are axial matter components at the receiving and intermediate sites on layer 2. At the launch-side splice the intermediate matter amplitude is zero. This is why treating every site as uniform populated medium would give a different answer.
4. [SourceSlope](LightDeflection/SourceSlope.lean) extends the existing off-source overlap derivative to the source site. At zero strength the matter phases agree. The squared norm of their difference has a local minimum there, so its first derivative vanishes. With G the existing C19 slice kernel, χref the populated reference radius and σ the derivative of the restoring function at χref²,

       P′(i) = 2 χref σ G(i) + 12 1_{i=0}/χref
       derivative of Re(conjugate(pᵢ) pₖ) = (P′(i) + P′(k))/2.

   The additional term is required at the origin. The zero-strength populated radius χref differs from the vacuum radius 19.
5. [PathDifferential](LightDeflection/PathDifferential.lean) differentiates the squared magnitude of the **sum** of the complex path amplitudes. This preserves their interference. [PathOrder](LightDeflection/PathOrder.lean) uses the Green-function reflection order. Every contributing intermediate site on an inner path lies on the axis or on the inward side, or has zero matter at the splice. The reflected outer path cannot have a larger first-order response. One explicit pair is strictly ordered.
6. [ShellSlope](LightDeflection/ShellSlope.lean) sums the pairs. The full-width coefficient L = ∂ₛD₀(0,2) is strictly positive. [NativeOnset](LightDeflection/NativeOnset.lean) turns that derivative into a finite-strength result. At the moving tip, for sufficiently small s > 0,

       (L/2)s < D₀(s,2) < 2Ls.

   This is linear growth in **source strength at one time**. The source neighborhood is existential. The proof supplies neither a numerical threshold nor a growth law in time for the whole pulse.

## 3. Why the same signal cannot establish sustained bending

The two-site causal bound gives |Y| + X ≤ 2(n+1) on the energy support. Let p be a cut's forward distance from launch. Multiplying by the positive energy and summing gives

    |F_Y| + F_X ≤ 2(n+1) E_front,       F_X ≥ p E_front
    |H| ≤ [2(n+1) − p] / p.

At p = 2n this is 1/n. [FrontExclusion](LightDeflection/FrontExclusion.lean) also proves H → 0 for every valid cut with p/n → 2. For any fixed b > 0, D_b eventually becomes strictly negative there. This rules out maintaining a positive angular floor on such cuts. It says nothing about whether D₀ stays positive while the slope shrinks. The bound follows from the lattice geometry and applies independently of the gravitational response.

For a slower cut, remove the tip's lateral numerator but keep the original full forward denominator. [TrailingBulk](LightDeflection/TrailingBulk.lean) proves that the resulting slope differs from the original by at most 1/n. More generally, removing the lateral contribution of any faster cut with p/n → 2 preserves the limit in both directions. This step requires no assumption that the tip's energy fades. Renormalizing by the remaining energy or forward moment would be a different operation.

## 4. What decides the rest

[ForceTangent](LightDeflection/ForceTangent.lean) differentiates the native carrier update. For each site let aₖ be the derivative at zero strength of the actual acceleration increment, including the factor h² and the coupled response. The initial field layers have zero derivative. Their subsequent response v is exactly

    v₀ = v₁ = 0
    vₙ₊₂ = 2vₙ₊₁ − vₙ + aₙ
    vₙ = Σ_{m=0}^{n−2} Σ_{k=0}^m aₖ   for n ≥ 2.

[WeakResponse](LightDeflection/WeakResponse.lean) replaces each energy square |z|² by 2 Re(z conjugate(z′)) at zero strength, using v for the field derivative. The theorem signedBehind sums those signed energy derivatives with their inward coordinates over exactly the sites between the slower cut and the tip. The cross terms can have either sign. At later updates the two-step path order no longer covers all paths.

The remaining estimate is the late-time sign and size of this trailing contribution relative to the full forward moment for a physically justified slower cut. For fixed positive s it needs uniform control of the nonlinear remainder, or a direct finite-strength estimate. Finite-time differentiation alone permits no exchange of limits. A surviving energy fraction, mode identification and cutoff stability are still needed for the outgoing-light claim.
