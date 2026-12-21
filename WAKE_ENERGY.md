# Energy behind the leading disturbance

[S1 and S2 definitions](PULSE_RULES.md) · [First contact and area cancellation](DIRECT_TRANSFER.md)

The paired update gives an exact sum for the intensity received after first contact. There is also a positive amount of energy stored behind the edge at every later sample. The part we can guarantee from the edge itself becomes arbitrarily small. The remaining interior contribution and the sign of the net transfer require separate estimates.

The hypotheses and units are unchanged. This calculation uses the v40.5 centered C19 equations, a source-free populated exterior, testShot 76 n, pitch 1/n, step h = 1/19, last sample N = 76n and receiver depths z = 2m for m = n or 2n. The [slab comparison](LightDeflection/SlabGuard.lean) identifies the guarded station fields of the finite launch with the plane solution. Exterior sums below are per depth representative in that exact plane solution. They evaluate the plane cut observable used in S2. They do not assert that the finite aperture fills an infinite plane.

## 1. S1 and the part the area force cannot change in one update

[WakeStep](LightDeflection/WakeStep.lean) applies the existing transverse χ split and the planar field equations. At layer k+1 write r = χ₂ and p = Ψ₂ for the two axial components. Subscripts here are component indices. Let a and b be the transverse next values computed from the actual two previous layers with the common area term removed from this update only. They include inertia, on-site terms and the χ spring. Write

    g = −(2/361) [lap(χ × Ψ)]₁
    t = h² g
    χ₀(next) = a + conj(p) t
    Ψ₀(next) = b − conj(r) t.

Take M = |r|² + |p|². Multiplying the first equation by conj(r) and the second by conj(p) makes the terms in t cancel. The perpendicular combination retains the full coupling. For M > 0, [WakeSquare](LightDeflection/WakeSquare.lean) proves the exact square identity

    Bₖ = |conj(r) a + conj(p) b|² / M
    Dₖ = |p a − r b + M t|² / M
    |χ₀(next)|² + |Ψ₀(next)|² = Bₖ + Dₖ.

If both axial components vanish, the area update is zero. In that case Bₖ = |a|² + |b|² and Dₖ = 0. No positive lower bound on M is assumed.

[WakeImpulse](LightDeflection/WakeImpulse.lean) connects Bₖ to the earlier freeSum cancellation and shows why Bₖ is the best one-step lower bound available when t is left unrestricted. Taking t = −(p a − r b)/M sets Dₖ to zero. This algebraic choice need not be realized by the C19 neighbors. The actual history fixes t and also determines a, b, r and p.

[WakePower](LightDeflection/WakePower.lean) sums the actual post-contact samples m+1 through N. The first detectable kick k = m−1 is excluded.

    afterAt(76,n,m) = (1/n) Σ_{m ≤ k < N} (Bₖ + Dₖ)
                    ≥ (1/n) Σ_{m ≤ k < N} Bₖ.

This observable is received transverse intensity. The fixed positive native time factor h is omitted as in the existing detector definition. The formula is exact even if the direction of the axial pair changes from one step to the next.

### A stronger bound from the entire driving record

For either field let u be the transverse sample sequence, λ the corresponding populated reference rotor and f its residual drive. The [driven equation](LightDeflection/ReceiverDrive.lean) gives

    fₖ = uₖ₊₂ − (λ + conj(λ)) uₖ₊₁ + uₖ
    |fₖ|² ≤ 4 (|uₖ₊₂|² + 2|uₖ₊₁|² + |uₖ|²).

[WakeNorm](LightDeflection/WakeNorm.lean) sums this bound using the unit rotors and zero initial transverse fields. [WakeBound](LightDeflection/WakeBound.lean) combines both fields, with Fₖ = |chiDriveₖ| + |psiDriveₖ|.

    Σ_{m ≤ k < N} Fₖ² ≤ 32 · weight(m,N).

The right side includes the first reading. Its normalized contribution tends to zero by [prefixGone](LightDeflection/LateWeight.lean). If at least c n later kicks have size b or greater for all sufficiently large n, every threshold strictly below c b²/32 eventually bounds the normalized later intensity from below. This improves the earlier c b²/192 estimate by a factor of six. The calculation supplies no fixed positive b and c for this history. A positive lower bound directly on the Bₖ sum would also suffice for sustained detection even without the count.

## 2. How much energy is behind the front?

[WakeWork](LightDeflection/WakeWork.lean) adds the transverse Ψ kinetic term to the existing [χ carrier energy](LightDeflection/CarrierEnergy.lean). Write E for this nonnegative sum. It includes χ motion and weighted χ links. It is a partial energy whose balance includes work from other degrees of freedom. A sum of E over snapshots can count stored energy repeatedly.

At time K the front reaches depth 2K. For z < 2K, define Hᵢₙ(K) as the sum of E over depths z through 2K−1. [WakeLink](LightDeflection/WakeLink.lean) and [WakeAccumulation](LightDeflection/WakeAccumulation.lean) give

    Hᵢₙ(K) ≥ 2 |χ₀(layer K+1, depth 2K)|² > 0.

The depth 2K−1 site has zero transverse χ on layer K. Its links to depth 2K have total weight 8. One square in their link energy therefore contributes 8/4 times the squared front amplitude. The bound concerns a link that touches the leading site. It does not require a separate pulse peak behind that site.

The accumulated storage Σ Hᵢₙ(K) is strictly positive for K = m+1 through 76n. [WakeEdge](LightDeflection/WakeEdge.lean) extends the leading contact estimate to any finite depth of the plane solution. [WakeFade](LightDeflection/WakeFade.lean) bounds just the guaranteed link contribution L, summed over the same times.

    0 < L ≤ Σ Hᵢₙ(K)
    L/n ≤ 152 (1/20)²ⁿ → 0.

The upper estimate applies to L alone. It says nothing about whether the rest of Hᵢₙ fades. In particular, the bound cannot supply an intensity floor at a fixed receiver.

## 3. S2 and the exact signed transfer

For the centered changes u = χ₀(k+2) − χ₀(k) and v = Ψ₀(k+2) − Ψ₀(k), the shared area interaction does work only through the perpendicular combination p u − r v. The paired work per update is

    J = [ Re(onC conj(u)) + Re(onP conj(v))
          + Re(g conj(p u − r v)) ] / 2.

Here onC and onP are the transverse on-site forces from the [native update](LightDeflection/Work.lean). The local increment of E equals J plus incoming minus outgoing χ carrier flow. [WakeStore](LightDeflection/WakeStore.lean) sums this over depth. [WakeExterior](LightDeflection/WakeExterior.lean) sums it over time for any z > 2. The initial transverse energy there is zero. The exit at depth 2N+3 is outside the two-layer stencil's reach for every update k < N.

    H = sum of E at time N over z through 2N+2
    W = sum of J on those depths over all updates k < N
    netCut = H − W.

[WakeReserve](LightDeflection/WakeReserve.lean) moves the on-site oscillator terms to endpoints. For each field its load is the coefficient multiplying the negative field in its on-site force, and its overlap is half the real inner product of two adjacent samples. W is exactly the accumulated changes in load times overlap, plus the perpendicular area work, minus the final sum of load times overlap. The initial overlap is zero. This retains signs, including cases where energy flows back into the background.

Let O be the existing [bypass and endpoint correction](LightDeflection/CutTrace.lean). The directly sampled flow is netCut − O. [WakeBudget](LightDeflection/WakeBudget.lean) proves

    min(netCut, direct sum) = H − W − max(0,O).

S2 requires this difference to be positive at each receiver. If a sign fails, W + max(0,O) must be strictly positive and at least H. The stored energy is positive, but the balance does not bound this correction below H. Positive storage can coexist with energy supplied locally. No sign has been assumed for the exchange.

## What remains

* **S1.** Bound the later intensity sum from below uniformly in n, or prove the original positive-density kick count. The first-link estimate cannot do this.
* **S2.** Show the accumulated work and positive correction together are strictly less than terminal storage at both cuts. The time sum of stored energy cannot replace signed transfer.

This continues V405-LENSING-DIRECT-TRANSFER. The [dependency pins](lake-manifest.json), existing Maxwell preparation, populated Metric rotors, C19 evolution, [depth reduction](LightDeflection/DepthUpdate.lean) and [first-contact bounds](LightDeflection/TipDominance.lean) are unchanged. The public and local provider checks distinguished the vacuum Maxwell family, the Dark Energy eigenphase reduction and the Dark Matter compact-launch residual from the present nonlinear shot. No simulation, change of acquisition window, new assumption on phase, or fitted speed enters these results. No conclusion about a limiting speed or the deflection coefficient follows yet.
