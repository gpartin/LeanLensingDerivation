# Which forces build up in phase?

[Original S1 and S2 tests](PULSE_RULES.md) · [Prior rotation bounds](ROTATION_BOUNDS.md)

The first arriving disturbance excites a particular combination of χ and Ψ at both stations. The response is strictly nonzero at every finite resolution and approaches zero at first arrival as the lattice is refined. The later response depends on how neighboring sites move relative to one another and how the local axes move during the pulse.

The main cancellation is exact. Measure the transverse push against the axial fields and subtract the reverse measurement of the axial push against the transverse fields. The local restoring terms and the area coupling cancel. The direct χ spring is the only explicit force left in this difference. The other forces still influence the fields being compared. This distinction matters when interpreting the result as light transport.

## Scope of the measurement

* **Discrete dynamics.** Each lattice site evolves two complex three-component vectors with the centered update. The 19-point neighborhood gives the compressed difference L on the plane history. The current derived here uses only those fields.
* **Receiver measurement.** The fixed-depth station readings and signed cuts are discrete diagnostics. They separate a passing signal from possible local exchange only to the extent proved below. Step indices and depth labels have not been converted to elapsed time and distance measured by an internal observer.
* **Continuum interpretation.** The refinement limit proved here applies to the leading mixed impulse in this source-free control. No continuum transport law, geodesic motion or gravitational deflection follows from it.

## 1. Measure the part of the actual drive that adds in phase

Use the same source-free v40.5 populated preparation [testShot 76 n](LightDeflection/RangeShot.lean), [plane data](LightDeflection/SlabSeed.lean), native step h = 1/19, pitch 1/n, and end index N = 76n. Put m = n or 2n and z = 2m. Take n ≥ 2 for both stations. A reading indexed by k uses layer k+1. The [guard](LightDeflection/SlabGuard.lean) connects the plane solution to the finite launch at the stations. No assumed period, fitted force or simulation enters the calculation.

At layer k+1 write C = χ[0], P = Ψ[0], r = χ[2] and p = Ψ[2]. Components 0 and 2 are transverse and axial respectively. A bar or conj denotes complex conjugation. Dχ and DΨ are full squared field lengths. The positive C19 difference along depth is

    Lx(z) = 18x(z) − 8[x(z−1)+x(z+1)] − x(z−2) − x(z+2).

Let R = radius0 and P₀ = pop0 denote the reference axial amplitudes. The reference rotations are α and β. The coefficients Mχ and MΨ are LeanMetric's massA(R,P₀) and massB(R,P₀). The exact local changes from those reference values and the area term are

    dχ = Mχ − DΨ − 3(Dχ−361)⁵/19⁸
    dΨ = MΨ − Dχ − DΨ
    A  = −(2/361) L(Cp−rP).

[MatchForce](LightDeflection/MatchForce.lean) expands the axial inputs in the native equations. Write fχ and fΨ for the residual axial pushes per update.

    fχ(k) = h² [dχ r − conj(P) A − 2 Lr]
    fΨ(k) = h² [dΨ p + conj(C) A].

A push can repeatedly arrive at the same point of a rotation. To isolate that part for w = α or β, undo its advancing phase before adding. The sign of the exponent follows the [existing slip recurrence](LightDeflection/CycleDrive.lean). Specifically this projection measures the drive proportional to conj(w)^(k+1).

    S(w,f,m,N) = Σ_{m ≤ k < N} w^(k+1) f(k)
    a = S / (N−m),  N > m.

[MatchBand](LightDeflection/MatchBand.lean) and [MatchSource](LightDeflection/MatchSource.lean) prove uniqueness. Subtracting conj(w)^(k+1) a from f(k) makes the weighted sum zero exactly for this a. No independence of the two conjugate frequencies on a finite interval is assumed.

For the axial sequence x, write sₖ = xₖ₊₁ − w xₖ. The native recurrence gives S = wᴺ s_N − wᵐ sₘ. Thus we can recover the *complex* departure, including its phase, from each prefix of the actual input.

    sχ_N = conj(α)ᴺ [Sχ + αᵐ (2/361)ᵐ (√360 − α R)]
    sΨ_N = conj(β)ᴺ SΨ.

[MatchSlip](LightDeflection/MatchSlip.lean) reuses the previous first-arrival proof. [MatchGrowth](LightDeflection/MatchGrowth.lean) shows what sustained phase matching would require at the end of the record.

    (N−m) |aχ| ≤ |r_N₊₁| + |r_N| + 35 (2/361)ᵐ
    (N−m) |aΨ| ≤ |p_N₊₁| + |p_N|.

If the final axial amplitudes stay bounded, these mean coefficients go to zero. No such uniform amplitude bound was assumed or proved. A small mean over a full interval also permits large intermediate responses.

## 2. Subtract the motion of the axes themselves

Let Fχ and FΨ be the [existing transverse residual pushes](LightDeflection/ReceiverDrive.lean). They include the reference subtraction, the area response and the direct χ spring. In the same notation,

    Fχ = h² [dχ C + conj(p) A − 2 LC]
    FΨ = h² [dΨ P − conj(r) A].

The local restoring coefficients are real. Their products cancel in the difference below. The two area contributions cancel in each paired projection. [MatchTorque](LightDeflection/MatchTorque.lean) proves

    Tₖ = conj(r) Fχ + conj(p) FΨ − conj(fχ) C − conj(fΨ) P
       = (2/361) [C conj(Lr) − conj(r) LC].

In plain language, the same local force can turn both the reference and the observed field together. Subtracting that common motion isolates what the neighbors contribute. This is a complex mixed current. Its sign or size alone cannot be interpreted as outward carrier energy.

[MatchLayer](LightDeflection/MatchLayer.lean) shows that Tₖ is the difference between the currents at adjacent cuts. For a link from i to j, use conj(rᵢ) Cⱼ − Cᵢ conj(rⱼ). Sum the links (z,z−1), (z,z−2), (z+1,z−1) with weights 8,1,1 and multiply by 2/361. The incoming cut minus the next cut gives Tₖ exactly.

[MatchCurrent](LightDeflection/MatchCurrent.lean) also telescopes in time. Let Xₖ = (Cₖ,Pₖ) and Yₖ = (rₖ,pₖ). Write [Y,X] = conj(r) C + conj(p) P.

    Jₖ = [Yₖ,Xₖ₊₁] − [Yₖ₊₁,Xₖ]
    Jₖ₊₁ − Jₖ = Tₖ
    I_K = Σ_{0 ≤ k < K} Tₖ = J_K at either station.

The initial term vanishes by the quiet cone. This is valid for the evolving nonlinear launch and all finite prefixes.

## 3. Compare the live axes with the reference oscillators

For transverse matching use the existing track(w,F,K) = Σ_{k<K} conj(w)^(k+1) F(k). Its phase convention is conjugate to the axial slip projection in section 1. Let δr = r − α^(k+1) R and δp = p − β^(k+1) P₀. [MatchMix](LightDeflection/MatchMix.lean) gives

    Eₖ = conj(fχ) C + conj(fΨ) P − conj(δr) Fχ − conj(δp) FΨ
    R track(α,Fχ,K) + P₀ track(β,FΨ,K) = I_K + Σ_{k<K} Eₖ.

The remaining correction E accounts for the moving axes. Dropping it would implicitly force the pulse to follow its background. At the first arrival K = m the correction sum vanishes exactly. The quiet cone leaves a single long link, yielding

    I_m = (2/361) conj(αᵐ R) leadC(m−1).

Here leadC is the actual front amplitude one station index closer to the launch. [MatchFront](LightDeflection/MatchFront.lean) and [MatchArrival](LightDeflection/MatchArrival.lean) prove strict excitation. [MatchFade](LightDeflection/MatchFade.lean) proves

    0 < |I_m| ≤ (2/361) R (1/20)^(m−1)  for m ≥ 2.

This tends to zero for every station sequence n ≤ m ≤ 2n. This estimate applies only to the first arrival.

## 4. Tests on the full pulse

**S1, how much survives.** [MatchGuard](LightDeflection/MatchGuard.lean) checks the pushes themselves on the guarded finite launch by comparing three consecutive layers. For each m ≤ k < 76n,

    |Tₖ + Eₖ| ≤ R kickSize(k).

Hence every step satisfying |Tₖ| ≥ R b + |Eₖ| contributes a kick of at least b. [MatchCount](LightDeflection/MatchCount.lean) proves inclusion in the original count. By the prior [force budget](LightDeflection/WakeBound.lean), at least c n such steps for fixed b,c > 0 eventually imply normalized later intensity above every threshold below c b²/32. We have not proved that count for the actual pulse.

**Reconstructing the signed signal.** [MatchRead](LightDeflection/MatchRead.lean) and [MatchTrace](LightDeflection/MatchTrace.lean) retain the phase of every prefix. Write

    Uₖ = αᵏ Iₖ
    Vₖ = αᵏ [Σ_{j<k} Eⱼ − P₀ track(β,FΨ,k)]
    carry(f,k) = conj(α)ᵏ Σ_{0 ≤ t ≤ k} αᵗ fₜ
    Aₖ = carry(U,k),  Bₖ = carry(V,k)
    R Cₖ₊₁ = Aₖ + Bₖ.

Aₖ is the accumulated spring contribution, Bₖ includes the moving axes and the Ψ subtraction. This identity reconstructs the observed χ field without dividing by any live amplitude. The Ψ reading is retained separately in the intensity.

**S2, direction.** Correlate Aₖ and Bₖ separately with the [same weighted change behind the cut](LightDeflection/CutTrace.lean), taking the real inner product and summing m+1 ≤ k < N. Call the results S and Q. Let O be the bypass plus endpoint correction, and T₀ = O + direct(m) include the first direct reading. [MatchDirection](LightDeflection/MatchDirection.lean) proves all three statements

    S + Q = R · lateTrace
    R · Σ residualWork = R (centerFlow − T₀) − (S + Q)
    both final flows positive  ↔  S + Q > R [max(0,O) − T₀].

The middle identity connects directly to the signed interior work from [the rotation proof](ROTATION_BOUNDS.md). The last test includes the initial reading and all three crossing links. It uses N = 76n at the specified stations.

For an absolute bound let D be the sum of the magnitudes of the individual terms in Q. [MatchPower](LightDeflection/MatchPower.lean) proves that S above the right-hand threshold by more than D suffices for S2. It also takes the larger of the prior guaranteed trace magnitude and (|S|−D)/R to strengthen the S1 intensity bound. These sufficient tests can lose cancellation. Failure of either sufficient bound would leave the exact question open.

## What would close the remaining gap?

The unresolved estimates concern this one nonlinear history as n grows. At each station we need enough later kicks, or a direct positive lower bound on normalized intensity, and a positive signed margin including Q. The first-arrival proof supplies neither. A useful target is the signed correlation between the spring term and the return term over the later interval. An estimate on the full-record axial mean alone cannot control that correlation. This result does not establish a transmission speed, bending angle or deflection coefficient.

## Reuse and limits of the comparison

The owner is LeanLensingDerivation at 330cf96f23d1d8394564776c45533498a5e6c3d8 plus its local rotation proof. The [dependency manifest](lake-manifest.json) retains the same revisions. The calculation reuses LeanMetric reference_rotors, the Maxwell phase bounds, the C19 plane reduction and the previous energy and receiver results. The mixed component current differs from the Ψ-only phase current in LeanGauge. The newer MaxwellPackets.lightBand at 363ca7580edfbaae06f59f595a7c2212291c9a58 concerns a free scalar mode sum. It does not supply a superposition rule for this populated nonlinear vector launch. The local audit uses the locked Maxwell revision 8ba1c40fa36fa88d01a8c658680f2f33d920c64f.
