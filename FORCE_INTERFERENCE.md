# When do the χ and Ψ forces reinforce each other?

**In the populated zero-source control, the coupling strengthens the direct χ spring along the first direction-sensitive path at every step.** At either receiver the full pulse also contains a longer link and later contributions. We can remove the first path from the test for sustained transmission of directional information with an explicit error bound. The sign of the remaining interference is open.

## 1. What the two launches measure

Keep the [preparation](RECIPROCAL_SIGNAL.md) and compare it with [the same wave with its spatial phase reversed](TRANSMISSION_MARKER.md). A difference tells us the receiver is sensitive to the original direction. It cannot assign each unit of arriving energy to its source. The physical forward run remains a separate measurement.

A site stores the complex vectors χ and Ψ. We follow the transverse components with index 0 and the axial components with index 2. Let n ≥ 1 be the refinement index, h = 1/19 the native tick, g = 2h² = 2/361 and N = 76n. At the two stations m = n and m = 2n the depth labels are 2m. These labels do not measure distance for an internal observer.

## 2. A sign that follows from the equations

Think of each complex amplitude as an arrow. A force helps if part of its arrow points along the existing arrow. Define the signed projection product

    dot(a,x) = Re(a conjugate(x)).

On the [first diagonal path](DIRECTIONAL_ARRIVAL.md), at depth 2k+1 and sample k+2, let x and y be the differences in χ₀ and Ψ₀. Write c for the live χ₂ and p for the common Ψ₂ at that site. The area interaction contributes a second arrow a.

    W = p x − c y
    a = conjugate(p) W / 361
    x_next = g (x + a).

The two launches have identical axial fields at this arrival. That lets us reuse [wedgeLaw and diagonal](LightDeflection/PairDiagonal.lean) without replacing the live fields by a linearized model. Substituting the Ψ update gives a recurrence for a itself in [coupledStep](LightDeflection/SignDepth.lean).

    a_next = g (t (x + a) + d a)
    t = pop0² / 361
    d = conjugate(β) c_next conjugate(v) / 361.

Here pop0 is the populated background matter amplitude, β is its phase rotation per tick, v is the undisturbed axial χ at the receiving site before the update, and c_next is the actual axial χ there afterward.

The [phase and clock bounds](LightDeflection/SignRotor.lean) give t ≥ 1/6 and |d − 1/2| ≤ 1/2. They use the prepared background rotations and the C19 weight of 9 on the affected side. At the first step y = 0. If dot(a,x) ≥ 0, even the most adverse allowed rotation can subtract at most |x+a|²/8 from the projected term before the common g² factor. The difference between 1/6 and 1/8 leaves a positive margin. Induction gives [reinforces and jointPower](LightDeflection/SignDepth.lean).

    dot(a,x) ≥ |x|² / 24
    |x + a|² ≥ (13/12) |x|² + |a|².

The existing [chiSeen](LightDeflection/PairFade.lean) gives x ≠ 0 for positive n. The in-phase component of a is therefore at least |x|/24. This is a lower bound on a local amplitude projection. The percentage of energy transmitted remains unknown. Both arrows are multiplied by g, and the previous overall decay bound still holds.

## 3. What actually arrives at a station

Let δⱼ be the difference of the two χ drives measured relative to the incident frequency at station j at its first direction-sensitive update. Before that update both launches agree there. [commonDrive and stationStart](LightDeflection/SignStation.lean) show that the local terms cancel at that instant. The neighbors one layer behind have total weight 8. The single neighbor two layers behind has weight 1. The finite aperture has enough guard space for the equal-depth calculation in [sameColumn](LightDeflection/SignDepth.lean).

    δₖ₊₁ = 8 xₖ₊₁ + g (δₖ + bₖ)
    bₖ = conjugate(pₖ) ΔWₖ / 361.

Here ΔWₖ is the forward minus reversed area component at the preceding even-depth site, sample k+2. It uses the full fields. The known positive projection applies to the term inside xₖ₊₁. It does not give the sign of bₖ.

Keep the repeated area contributions on the longer link by defining

    B₀ = 0
    Bₖ₊₁ = g (Bₖ + bₖ).

[carryError](LightDeflection/SignCarry.lean) proves |δₘ − Bₘ| ≤ (1/10)ᵐ for m ≤ 2n. This bound includes the initial launch difference. The area terms themselves still depend on the full evolving fields.

## 4. The full recording

Now hold the station m fixed. Write fⱼ for the difference of the two drives there at update j. In particular fₘ = δₘ. The [previous phase weights](LightDeflection/PairWeights.lean) Cⱼ already include the last sample. The full and reduced readings are

    S = Σ[j=m,…,N−1] Cⱼ fⱼ
    R = Cₘ Bₘ + Σ[j=m+1,…,N−1] Cⱼ fⱼ
    |S − R| ≤ 152 n (1/10)ⁿ        for n ≤ m ≤ 2n.

The error tends to zero. [contrastSurvival](LightDeflection/SignCarry.lean) proves that the squared difference of the two frequency-matched station readings stays bounded away from zero exactly when |R|² does. This rules out the known reinforcing path alone as the explanation for sustained directional detection. It leaves the other paths and times intact.

[SignScore](LightDeflection/SignScore.lean) evaluates constructive and destructive interference on either the original recording or the paired difference. For a weighted contribution z and the sum U of all earlier contributions, the change in squared amplitude is

    |U + z|² − |U|² = |z|² + 2 dot(z,U).

The proof sums those signed changes over the recording. It also keeps the cross terms between the direct spring, the area coupling and the local terms. Opposing directions make the cross term negative. The squared amplitude decreases only if that negative term outweighs |z|². The result is a coherent response, distinct from signed energy transport.

## What remains open

For the paired recording the next sign to determine is the cross term between Cₘ Bₘ and the later sum in R, including their relative phase. For the forward experiment [transmission](LightDeflection/SignScore.lean) requires a uniform positive lower bound on the forward score and the [signed crossing inequality](LightDeflection/MarkerFlow.lean) at both stations. A difference between the launches cannot by itself prove either condition. No uniform lower bound or net sign for the entire pulse has been established.

No physical speed, persistent bending or deflection coefficient follows yet. These are analytic results for the v40.5 equations using the [existing dependency pins](lake-manifest.json). No simulations or changes of preparation were used for the forward experiment.
