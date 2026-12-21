# Stage 14z follow-up · What determines the last part of the pulse?

**At any finite cutoff we can now compute actual sideways transport from three signed contributions and one endpoint term.** The direct spring forces on bonds internal to the slab cancel in the change of the sideways current. The remaining spring contribution is on the slab boundary. The direction of the complete weak-source pulse remains open.

This continues [the detector-band calculation](DETECTOR_BAND.md) under the same v40.5 dynamics. It uses the raw transverse χ channel, full causal aperture and the slab at depths 2 and 3. The positive-impact convention counts travel toward smaller lateral coordinate as inward. A change in the center of brightness can also arise from uneven exchange. That separate contribution is absent from the definition of sideways transport here.

## 1. Count the field values that carry lateral current

Let xₙ(i) be the complex transverse χ component at layer n and site i. For each directed C19 neighbor d, let l be the neighboring site, w the bond weight and σ the signed lateral coordinate of i minus that of l. The real inner product is ⟨a,b⟩ = Re(a conjugate(b)). Define

    Kₙ = Σᵢ Σ_d (σ w / 4) [⟨xₙ(i), xₙ₊₁(l)⟩ − ⟨xₙ₊₁(i), xₙ(l)⟩].

The sum over i covers the full active part of the slab. This measures how the phases and amplitudes at neighboring sites change relative to one another. Let Dₙ be cumulative inward transverse energy transport, using the existing normalization. Then

    Dₙ₊₁ − Dₙ = Kₙ + Kₙ₊₁.

The squared amplitudes that appear separately when expanding the current cancel after summing over each complete slice. The cancellation uses the equal depth change, opposite lateral change and equal weight of the paired directions. It can fail on a clipped aperture. See [SliceCancellation](LightDeflection/SliceCancellation.lean) and [SidewaysPair](LightDeflection/SidewaysPair.lean).

## 2. Apply the native equations

Insert the centered time update for xₙ₊₂. Write Jₙ = Kₙ₊₁ − Kₙ and h = 1/19. [LateralDrive](LightDeflection/LateralDrive.lean) proves

    Jₙ = h² (restoring contribution + area coupling + 2 × boundary contribution).

All three terms use the native state at layer n+1. The restoring contribution sums (R(l)−R(i)) ⟨x(i),x(l)⟩ with the same signed weights as K. Here R is the local density-dependent coefficient in [the force equation](BEAM_IMPULSE.md). A spatially equal coefficient drops out. The coupling replaces the second field in the bracket defining K with the directed χ–Ψ area term.

For the spring, translating a neighbor step and taking the weighted stencil commute. Each resulting transfer through an interior bond has an equal and opposite partner at its other end. [SpringBoundary](LightDeflection/SpringBoundary.lean) proves this cancellation and removes the artificial edge of the finite causal patch. Only the two physical boundaries of the slab remain. Springs still affect the evolving fields.

**Control.** With source strength exactly zero, the mirror symmetry of the actual two-site preparation forces K, J and D to vanish for every cutoff. This holds even though the downstream reference medium remains populated. It gives no sign for a nonzero source.

## 3. Track the endpoint exactly

Define the signed force sum

    Hₙ = −Σ_{k<n} (2k+1) Jₖ = Dₙ − 2n Kₙ.

The factor 2k+1 follows from adding adjacent time layers. The last term 2n Kₙ may matter even when Kₙ is small. By [SignedDrive](LightDeflection/SignedDrive.lean), |Kₙ| ≤ Bₙ, where B is the weighted transverse energy in the four detector layers from Stage 14z.

For any two cutoffs n ≤ m the following bound holds without a convergence assumption.

    min_{n≤k≤m} Hₖ ≤ Dₙ − 2n Kₘ ≤ max_{n≤k≤m} Hₖ.

[SignedRemainder](LightDeflection/SignedRemainder.lean) compares the adjacent-layer sum with its values at the smallest and largest K on that interval. This avoids replacing the signed contributions by their absolute values.

## 4. What would settle the sign?

Say the band gets arbitrarily quiet if, after any chosen time, there is a later sample with B as small as desired. This allows arrivals between quiet samples. Under that condition, [DriveRemainder](LightDeflection/DriveRemainder.lean) proves the following.

* If H stays above a fixed positive floor after N, D stays above that floor after N.
* Equivalently for this sufficient test, every later partial sum of (2k+1) Jₖ starting at N must remain below H_N by a common positive margin. Returns can cancel.
* If H converges to a finite value, D converges to the same value and n |Kₙ| tends to zero. Under this convergence condition the limiting transport is strictly inward exactly when H has an eventual positive floor.

This route to the sign of **transport** needs no absolute time sum of the band energy. It does not by itself settle the power denominators, uneven exchange, or the remote direction of escaping energy.

## 5. How quickly do the detector layers clear?

Write rₙ = Bₙ − Bₙ₊₁ for signed release, including flow and work on the channel. For a starting cutoff N define

    Aₘ = Σ_{k<m} (2k+1) r_{N+k}
    Uₘ = Σ_{k<m} (B_{N+k} + B_{N+k+1})
    Aₘ = Uₘ − 2m B_{N+m}.

[ReleaseRate](LightDeflection/ReleaseRate.lean) proves two distinct implications.

1. If the band gets arbitrarily quiet and every Aₘ is bounded above by the same C, then B tends to zero and every Uₘ is at most C. The previous Stage 14z bound on remaining detector changes now applies without assuming full clearance in advance.
2. If Aₘ converges, B tends to a residual b ≥ 0 with m |B_{N+m} − b| → 0. The residual is zero exactly when arbitrarily late quiet samples exist. In that case, if all release sums from index m onward lie within ε of their limit, then B_{N+m} ≤ ε/m for m > 0.

This is a conditional rate, not a measured decay law for the launch. The distinction matters. Even perfect cancellation of signed release is compatible with a constant positive energy sequence in the scalar identity. The identity alone cannot exclude persistent activity.

## V2 decision

The actual upstream launch still needs a proof of arbitrarily late quiet samples or a characterization of the residual. It also needs an estimate of the signed restoring, coupling and boundary sum for nonzero source strength. Neither follows from the zero-source control. No simulation or late-time fit was used. The [V2 roadmap](V2.md) distinguishes the finite-distance transport result from a distant outgoing direction.
