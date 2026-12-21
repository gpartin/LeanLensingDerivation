# How much of the incoming light gets through?

**The first flash tells us that a disturbance arrived. It carries no information about which of two opposite incident directions we chose.** A later part of the signal can tell them apart. We can prove this one layer into the populated medium. How much survives to the two receivers remains open.

We now have three separate measurements. One asks how much of a recording follows the original rhythm. Another asks whether that part changes when the incoming wave reverses. The third checks which way energy flows across the receiver plane. They answer different questions because the surrounding fields can exchange energy with the wave.

## Hold the boundary fixed

The [test](RECIPROCAL_SIGNAL.md) uses the populated v40.5 history. A lattice site stores the complex vector fields χ and Ψ. We examine their transverse components χ₀ and Ψ₀, where the subscript here denotes component index zero. Depth is the sum of two lattice coordinates. It labels sites. An observer still needs a clock and a ruler to measure a physical speed.

Let n ≥ 1 index refinement, e = 1/n, h = 1/19 the native tick, θ the exact Maxwell phase advance per update, and N = 76n. The receivers have labels m = n and m = 2n at depths 2m. The record contains samples 1 through N+1. Keep the window, source strength, patch and populated history fixed. At depth j ≤ 0 inside the aperture, the two initial layers of the incoming transverse component are

    forward     exp(i( ej − kθ))
    comparison  exp(i(−ej − kθ))       k = 0, 1.

The [forward history](LightDeflection/MarkerShot.lean) at zero source is exactly the original testShot 76 n. The second history is a diagnostic control. Both evolve freely. We reuse the [spatial reversal construction](LightDeflection/Orientation.lean) and the [Maxwell carrier](https://github.com/gpartin/LeanMaxwellDerivation/blob/ffd12ee39620607db2a9ed13b843a3b6d2896e5c/LeanMaxwellDerivation/Carrier.lean). A one-plane input would erase the distinction. Here the aperture includes multiple depths.

[**equalStart and firstBlind**](LightDeflection/MarkerMatch.lean) prove equal initial χ carrier energy at every site and equality of both full fields through the first nonzero station sample, k = m+1. The two launches agree at depth zero. Each update can cover at most two depth units. Information from behind the boundary therefore cannot reach that first sample. [**initialReverse**](LightDeflection/MarkerBond.lean) also proves the initial signed link imbalance changes sign.

## The first measurable difference

Write Δχ for the forward reading minus the comparison reading of χ₀. At update 2 and depth 1, exactly one neighbor reaches depth −1. All the other neighbors agree. On that one link Ψ starts at zero, so the χ–Ψ area term there vanishes. Applying the existing [one-link identity](LightDeflection/Edge.lean) to the coupled update gives

    Δχ(2, i) = (2/361) Δχ(1, back i).
    ΔΨ(2, i) = 0.

At the central depth-one site, [**firstPower and directionSeen**](LightDeflection/MarkerBond.lean) give

    |Δχ|² = (2/361)² · 4 sin²(1/n) > 0.

[**firstScale**](LightDeflection/MarkerFlow.lean) proves that n² times this quantity tends to 4(2/361)². The distinction is real and shrinks under refinement. The factor 2/361 measures a one-update amplitude difference. Squaring it gives no full-pulse transmission percentage. The two receivers are much farther away.

## Separate the part following the incoming rhythm

Let w = exp(iθ), xⱼ be the complex χ₀ reading at sample j and pⱼ the corresponding Ψ₀ reading. Rotate each reading back by the phase the original wave would have acquired, then average. A steady wave at the input frequency adds in step. A changing phase can cancel.

    yⱼ = wʲ xⱼ
    A  = (Σ yⱼ)/(N+1)                       j = 1,…,N+1
    I  = Σ (|xⱼ|² + |pⱼ|²)
       = (N+1)|A|² + Σ (|yⱼ − A|² + |pⱼ|²).

[**calibration**](LightDeflection/MarkerMean.lean) returns the incident spatial phase exactly for an uninterrupted Maxwell wave. [**reading and shareBounds**](LightDeflection/MarkerRead.lean) give the fraction (N+1)|A|²/I between zero and one for the forward record. This includes the quiet time before arrival. A delayed, distorted or frequency-shifted wave can score low. The background can also generate a signal at this frequency.

To test direction, subtract the two complex averages **before** squaring. By **lateOnly** every sample through the first flash drops out exactly. For m = dn, d = 1 or 2, [**referenceAt and distinctReference**](LightDeflection/MarkerDetector.lean) give the unobstructed difference power 4 sin²(2d) > 0. Define

    G = |A_forward − A_comparison|² / (4 sin²(2d)).

An uninterrupted pair scores one. Identical responses score zero. Nonlinear amplification can give more than one. A nonzero G alone could come from the comparison run, and a common response can include real transmitted energy. The sign of the forward flow needs its own check.

## Calculate the response from χ and Ψ

[**driveEq**](LightDeflection/MarkerDrive.lean) reuses the [force decomposition](LightDeflection/ReceiverDrive.lean) with the incident frequency. At the station, x₀ = x₁ = 0. For each update j define

    fⱼ = xⱼ₊₂ − (w + conjugate(w)) xⱼ₊₁ + xⱼ
       = (2 − w − conjugate(w)) xⱼ₊₁
         + h² (onC + 2 · bonds(pullC))ⱼ₊₁.

The last line takes the on-site and neighboring terms from the actual fields. It retains the changing restoring force and the coupling. [**slipTrack**](LightDeflection/CycleDrive.lean) sums this recurrence with the incoming phase. Sum those partial sums over the observation window to get **responseLaw**

    R = w Σ[k=0…N] Σ[j=0…k−1] wʲ⁺¹ fⱼ − w² y[N+1]
    R = (1 − w²)(N+1) A.

Here the endpoint is the last sample, y at N+1. An early force occurs in more partial sums than a late one. A force of the opposite phase can undo its contribution. Dropping the endpoint changes the result.

Write ω for Wave.freq in the chosen direction. [**factorLimit**](LightDeflection/MarkerLimit.lean) gives

    |(1 − w²)(N+1)|² → J = (152 hω)² > 0.

Thus the normalization neither vanishes nor diverges. **survivalTest** proves a uniform positive lower bound for |A|² is equivalent to one for |R|². **contrastTest** gives the same equivalence for the paired differences. [**measuredLimit**](LightDeflection/MarkerDetector.lean) gives an exact target at each station for any proposed gain g

    G → g    if and only if    |R_forward − R_comparison|² → J · 4 sin²(2d) · g.

No value of g has been assumed or established.

## Check whether the energy moves forward

Use the [previous planar budget](LAUNCH_ENERGY.md). Let F be the signed flow per cell of the smooth upstream reference over N updates. The reference uses the planar continuation, outside the influence of the sharp boundary. It does not measure the edge of the finite aperture. [**harmonicFlux and inputLimit**](LightDeflection/MarkerInput.lean) give

    F = 76n · 2 sin θ · (8 sin e + 2 sin(2e))
    n F → 1824 hω > 0.

The earlier limit of 10 native carrier energy units includes the sharp boundary. Using that total as the incident wave denominator would mix two scales.

Let P and Q be the actual signed central crossings for the forward and reversed launches. [**netSplit and transferLimit**](LightDeflection/MarkerFlow.lean) isolate the component that changes sign under swapping the runs

    H = (P + Q)/2       D = (P − Q)/2       T = D/F
    P = H + F T
    T → t    if and only if    n D → 1824 hω t.

This signed comparison removes any term identical in the two runs. Interactions that change under reversal remain. T can be negative or exceed one. We have no unique labeling of each unit of energy after nonlinear mixing.

The established [cut identity](LightDeflection/CutTrace.lean) includes O, the contribution from links that skip a plane and from the endpoints. For n sufficiently large, **directionalPass** proves that both net and direct forward flow are positive exactly when

    T > (max(0, O) − H)/F.

## What remains for the derivation

Apply [**stationTest**](LightDeflection/MarkerFlow.lean) at m = n and m = 2n. Two estimates would suffice for the existing intensity and sign requirements.

1. Bound |R_forward|² away from zero uniformly as n grows. [**sufficient**](LightDeflection/MarkerRead.lean) and [**lateFloor**](LightDeflection/LaterPassage.lean) then give a positive scaled later intensity. A vanishing coherent average alone would leave other frequencies possible.
2. Establish the strict signed inequality above at both stations. Keep the common flow and the correction together. To quantify directional retention, also evaluate the difference of the two force sums against the unobstructed reference.

The source-free measurement precedes the physical time and distance calibration. The joint comparison uses the independent slow-matter coefficient K, the escaping light response L and their limits on the same background. The coefficient L/K has not been computed. No simulation, fitted parameter, change of preparation for the main run, or new dependency was used. See the [pinned providers](lake-manifest.json).
