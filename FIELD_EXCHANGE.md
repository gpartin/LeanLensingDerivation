# How much energy can the surrounding fields supply or absorb?

[Receiver tests](PULSE_RULES.md) · [Earlier energy balance](WAKE_ENERGY.md)

The v40.5 equations bound the energy added to and removed from the transverse system over the complete recording. The bound depends on the field history. I have not established a positive lower bound on the later signal that survives refinement, or positive final net and direct carrier flow at both receivers.

The source-free populated control is unchanged. The pitch is 1/n, the native step is 1/19 and the last sample is N = 76n. The receiver index m is n or 2n. Its depth is z = 2m. Take n ≥ 2 for statements about both receivers. The sums are per plane representative over updates 0 ≤ k < N and depths z through 2N+2 in the [exact depth solution](LightDeflection/DepthUpdate.lean). The guarded comparison with the finite launch applies at the stations. Energy here means the previously defined χ carrier energy plus transverse Ψ kinetic energy. Exchange is work on this subsystem, including the area interaction. It is not all energy of the lattice.

## The result in plain language

A cell can give energy to the pulse on one update and take it back later. Counting only gains overstates the net contribution. Counting only the final energy misses the returns. The calculation measures both directions and keeps track of energy crossing the boundary. After the cancellations, the remaining interior term measures how much the restoring force changes **when tested on the same field values**. This avoids counting ordinary wave motion twice.

At the leading edge we get an exact result. The interior term is zero up through update k = m, one update after the kick that produces the first reading. At first contact the work is entirely accounted for by a signed endpoint term. Neither statement makes the total exchange zero during the rest of the pulse.

## 1. Field quantities in the bound

Write Xₖ = (χ₀, Ψ₀) for the transverse components at layer k and rₖ = χ₂, pₖ = Ψ₂ for the axial components. Subscripts 0 and 2 on the fields are component indices. For a test pair Y = (c,d), set

    Tₖ Y = pₖ c − rₖ d
    L f(z) = 18f(z) − 8[f(z−1)+f(z+1)] − f(z−2) − f(z+2)
    Kₖ Y = (aₖ c + (2/361) conj(pₖ) L(Tₖ Y),
            bₖ d − (2/361) conj(rₖ) L(Tₖ Y)).

Here aₖ = |Ψ|² + 3(|χ|² − 361)⁵ / 19⁸ and bₖ = |χ|² + |Ψ|² use the full vector densities at layer k. Kₖ collects the on-site and area restoring terms. The direct χ spring is already included in the carrier balance. The index k specifies the actual coefficients for that layer. No constant-background approximation is made.

Using the real part of the complex inner product, [SupplyField](LightDeflection/SupplyField.lean) and [SupplyLaw](LightDeflection/SupplyLaw.lean) give the signed work at each update and depth

    Jₖ = ½ ⟨Kₖ₊₁ Xₖ₊₁, Xₖ − Xₖ₊₂⟩.

Let S sum max(0,Jₖ) and A sum max(0,−Jₖ) over all updates and depths. Write W = S − A. With ‖·‖ the two-component Euclidean norm, the two field bounds are

    G = ½ Σ ‖Kₖ₊₁ Xₖ₊₁‖ ‖Xₖ₊₂ − Xₖ‖
    D = ½ Σ ‖(Kₖ₊₁ − Kₖ) Xₖ₊₁‖ ‖Xₖ‖.

[SupplySum](LightDeflection/SupplySum.lean) bounds S + A by G. The second estimate uses D only after the internal exchanges below have canceled. [SupplyBounds](LightDeflection/SupplyBounds.lean) proves that each sum of products is at least as tight as the corresponding product of whole-record root-sum-squares.

## 2. Which terms actually survive?

At one depth define Qₖ = ½ ⟨Kₖ Xₖ, Xₖ₊₁⟩. For two depth functions a = Tₖ Xₖ and b = Tₖ Xₖ₊₁, define

    e(i,j) = [Re(a(j) conj(b(i))) − Re(b(j) conj(a(i)))] / 361
    Bₖ(z) = 8e(z,z−1) + e(z,z−2) + e(z+1,z−1).

[SupplyGreen](LightDeflection/SupplyGreen.lean) proves that the interior bond terms reduce to Bₖ(z) − Bₖ(z+1) at each depth. Both long links are required. Summing over depth leaves the entrance boundary, since the [far boundary is silent](LightDeflection/SupplyExit.lean). Summing over time leaves the final Q because its [initial value is zero](LightDeflection/SupplyRow.lean).

    R = Σₖ Bₖ(z) − Σdepth Q_N
    W = R + ½ Σ ⟨(Kₖ₊₁ − Kₖ) Xₖ₊₁, Xₖ⟩.

The endpoint Q is signed. Dropping it or assuming it is positive would change the result. [SupplyStart](LightDeflection/SupplyStart.lean) proves the first-contact statement above from exact transverse silence ahead of the front.

The [net and separate work limits](LightDeflection/SupplyBounds.lean) now read

    Lw = max(−G, R − D)       Uw = min(G, R + D)
    Lw ≤ W ≤ Uw
    S ≤ (G + Uw)/2            A ≤ (G − Lw)/2.

The last two quantities bound total supply and total absorption separately. The interval bounds net work only. No sign of W is assumed.

## 3. Consequences at the two receivers

**S2, direction.** H is the terminal exterior energy from [WakeExterior](LightDeflection/WakeExterior.lean). O is the signed bypass and endpoint correction in [CutTrace](LightDeflection/CutTrace.lean). [SupplySign](LightDeflection/SupplySign.lean) gives

    H − Uw ≤ net flow ≤ H − Lw
    H − Uw − max(0,O) ≤ min(net flow, direct flow) ≤ H − Lw − max(0,O).

If the lower edge for the smaller flow is positive at both receivers for every sufficiently large n, S2 follows. If S2 fails at a receiver, D must be at least H − R − max(0,O) there. This last condition gives information only where that threshold is positive.

**S1, late receiver intensity.** The direct sum through update m−1 is zero. The direct sample at k = m uses the first nonzero reading. Remove that sample explicitly. Put T = O + direct(m), and let F be the distance from T to the interval [H − Uw, H − Lw].

    F = max(0, H − Uw − T, T − H + Lw).

Let C be the sum of squared upstream differences from [behind](LightDeflection/CutTrace.lean), restricted to m+1 ≤ k < N. Let I = afterAt(76,n,m) be the sum of received transverse intensities from samples m+1 through N, divided by n. [SupplyTrace](LightDeflection/SupplyTrace.lean) uses the existing one-sample square bound and optimizes its multiplier. [SupplyIntensity](LightDeflection/SupplyIntensity.lean) proves

    F²/n ≤ C I.

For C > 0 this gives I ≥ F²/(n C). If C is zero the product inequality forces F to vanish. If T lies inside the interval, this estimate supplies only I ≥ 0. A zero lower bound cannot show that the pulse disappears.

**How much can the receiver itself contribute?** [SupplyLayers](LightDeflection/SupplyLayers.lean) removes the receiver row from the exterior sum. Keep its k = m+1 coefficient change separately because that term still pairs with the first reading. Let V sum ‖(Kₖ₊₁ − Kₖ) Xₖ₊₁‖² at that station over m+2 ≤ k < N. Let W₀ include R, the signed coefficient-change work at greater depths and the receiver's k = m+1 contribution. [SupplyJoint](LightDeflection/SupplyJoint.lean) then gives a second estimate without treating the receiver's later work as an independent source.

    (H − W₀ − T)² / n ≤ (√C + √V/2)² I.

Neither bound provides a uniform positive floor without further information about this evolving record. A uniform floor would settle the sustained-detection goal. The original sufficient S1 criterion of at least c n kicks of fixed size b also remains unproved. These intensity estimates alone cannot fix the sign of the transport.

## Scope and reuse

The calculation continues V405-LENSING-WAKE-ENERGY using the [same pins](lake-manifest.json), C19 depth compression, populated reference solution, carrier balance, finite support and one-sample inequality. Local and public provider checks found related results for a prepared Maxwell vacuum wave, a two-step Dark Matter probe, a Dark Energy carrier eigenphase, and a periodic Dirac tangent sector. Their hypotheses do not establish the work bounds on this nonlinear launch. No dependency, preparation or cutoff changed.

The outstanding comparison is quantitative. The interior change of the restoring operator has to be small enough relative to terminal storage after signed boundary corrections, or its favorable sign must be established directly. The positive parts of the resulting intensity estimates also have to survive the joint distance and time limit. The finite identities provide no numerical fraction of the pulse, limiting speed or deflection coefficient. No simulation was used.
