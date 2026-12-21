# How much of the changing restoring force cancels?

[Receiver tests](PULSE_RULES.md) · [Energy balance](FIELD_EXCHANGE.md)

A change in the angle between χ and Ψ can make the restoring force look different even when the background is following its usual rotation. We can remove that rotation from the interior work exactly. Its contribution moves into a boundary term and an end-of-record term. Other changes can cancel or reinforce each other. The calculation bounds those changes without assuming that they average to zero.

At the first arrival the axial part of Ψ follows the background rotation exactly. The axial part of χ already departs from it by a strictly positive amount in magnitude. This result concerns the first arrival only. It does not decide whether later pushes reinforce each other.

## 1. Fixed experiment and quantities

Use the same v40.5 source-free populated launch, testShot 76 n. The pitch is 1/n, the native update interval is 1/19, and the last update index is N = 76n. The stations have m = n and m = 2n, depth z = 2m, with n ≥ 2. Sum over 0 ≤ k < N and depths z through 2N+2 of the [exact plane reduction](LightDeflection/DepthUpdate.lean). The guarded comparison with the finite launch applies at the stations. As in [the existing balance](FIELD_EXCHANGE.md), W is signed work on the χ carrier and transverse Ψ kinetic subsystem, per plane representative. This calculation leaves the measured flow, time step and receiver definitions unchanged.

Let Xₖ = (Cₖ,Pₖ) denote the transverse components χ[0] and Ψ[0]. Let rₖ and pₖ denote the axial components χ[2] and Ψ[2]. Conjugation is written with a bar or conj. The real inner product takes the real part of the complex pairing. Kₖ is the on-site and area restoring operator from [SupplyField](LightDeflection/SupplyField.lean). Its coefficients are evaluated at layer k. The direct χ spring is already in the carrier balance.

## 2. Subtract the background rotation exactly

LeanMetric's reference_rotors and the existing ambient solution give distinct unit phase advances α for χ and β for Ψ. Their relative advance is q = β conj(α). Write U(c,d) = (c,q d). U† reverses that advance. [CyclePhase](LightDeflection/CyclePhase.lean) and [CycleResidual](LightDeflection/CycleResidual.lean) compare two restoring forces on the **same next field**.

    dₖ = (Kₖ₊₁ − U Kₖ U†) Xₖ₊₁
    ρₖ = ½ ⟨dₖ, U Xₖ⟩

Why is this comparison valid for the evolving pulse? The transverse Ψ equation gives the exact restoring term 361(2Pₖ₊₁ − Pₖ − Pₖ₊₂). [CycleMatter](LightDeflection/CycleMatter.lean) uses this to express the change in the work pairing as the difference between successive values of

    B(u,v) = (361/2) [Re(1−q)(|u|²+|v|²) − 2⟨v,(1−q)u⟩].

Internal values of B then cancel. [CyclePair](LightDeflection/CyclePair.lean) reuses the spatial difference identity across the three crossing links of the depth stencil. [CycleSum](LightDeflection/CycleSum.lean) sums both identities.

    savedₖ = ½ ⟨Kₖ Xₖ, U† Xₖ₊₁⟩ − B(Pₖ,Pₖ₊₁)
    R = sum of phasePass at the cut − sum of saved_N across the exterior
    W = R + Σ ρₖ

Here phasePass is the original skew cut pairing applied to the current area and the next area evaluated with the old axes and U† Xₖ₊₁. The initial saved sum and the far boundary vanish by finite reach. R can have either sign. This identity holds for arbitrary record lengths, including fractions of an oscillation. It requires no periodicity assumption.

## 3. Bound the changes that remain

Let Dχ and DΨ be the squared lengths of the full χ and Ψ vectors. A prime denotes the next update, and ΔD = D′ − D. The axial departures from rotation are sχ = r′ − αr and sΨ = p′ − βp. The depth stencil is Lf(j) = 18f(j) − 8[f(j−1)+f(j+1)] − f(j−2) − f(j+2).

    E = C′ sΨ − sχ P′                 g = L(C′ p′ − r′ P′)
    A = |ΔDΨ| + (15/19⁸) max(|Dχ′−361|, |Dχ−361|)⁴ |ΔDχ|
    B₁ = |ΔDχ| + |ΔDΨ|
    Mχ = A |C′|  + (2/361)(|sΨ| |g| + |p| |L E|)
    MΨ = B₁ |P′| + (2/361)(|sχ| |g| + |r| |L E|)

[CycleLoad](LightDeflection/CycleLoad.lean) bounds the fifth-power change in the restoring coefficient. [CycleBound](LightDeflection/CycleBound.lean) proves |dχ| ≤ Mχ, |dΨ| ≤ MΨ and |ρₖ| ≤ (Mχ |C| + MΨ |P|)/2. A steady density with exact axial rotation throughout the stencil gives zero residual work. [CycleTest](LightDeflection/CycleTest.lean) checks the rigid case and rules out imposing it throughout this launch.

## 4. What the actual launch does

[CycleAxis](LightDeflection/CycleAxis.lean) uses the quiet cone and the existing front propagation proof. [CycleSeed](LightDeflection/CycleSeed.lean) substitutes the launch value. At depth 2m on update m → m+1,

    sΨ = 0
    sχ = (2/361)ᵐ (√360 − α radius0)
    2 (2/361)ᵐ < |sχ| ≤ 35 (2/361)ᵐ.

Here radius0 is the reference χ amplitude. This departure shrinks rapidly as the station index grows. The previous transverse field Xₘ is zero there, so the departure alone supplies no positive work estimate.

For either axial field x and its advance w = α or β, [CycleInput](LightDeflection/CycleInput.lean) uses the actual native acceleration at k+1 to identify the driving term

    fₖ = xₖ₊₂ − (w + conj(w)) xₖ₊₁ + xₖ
       = (2 − w − conj(w)) xₖ₊₁ + accelerationₖ₊₁ / 361.
    sₖ = xₖ₊₁ − w xₖ
    wᴺ s_N − wᵐ sₘ = Σ_{m ≤ k < N} w^(k+1) fₖ.

[CycleDrive](LightDeflection/CycleDrive.lean) reuses [summation by parts](LightDeflection/Oscillation.lean). For any complex comparison factor v, the magnitude of the last sum times |conj(w) − v| is bounded by

    V(v) = |fₘ| + |f_N| + Σ_{m ≤ k < N} |fₖ₊₁ − v fₖ|.

The estimate uses f_N, one input beyond the summed interval. With v = 1 the existing Maxwell bounds yield [CycleLimit](LightDeflection/CycleLimit.lean)

    0.36 |sχ_N| ≤ Vχ(1) + 0.36 · 35 (2/361)ᵐ
    0.80 |sΨ_N| ≤ VΨ(1).

These constants lower-bound phase separation. A force that repeatedly pushes at just the right phase can accumulate. For the test sequence fₖ = conj(w)^(k+1) a, the weighted sum from zero is exactly N a. This algebraic check explains why rotation alone cannot justify averaging. Whether the nonlinear launch generates a sustained contribution of this kind remains unknown.

## 5. Credit successive cancellations and test the receivers

Let hₖ be the depth sum of ρₖ. [CyclePairing](LightDeflection/CyclePairing.lean) uses every adjacent pair, retaining both ends of the record.

    credit(a,b) = (|a| + |b| − |a+b|)/2
    D = Σ |hₖ| − Σ_{0 ≤ k < N−1} credit(hₖ,hₖ₊₁)
    |W − R| ≤ D ≤ Σ (Mχ |C| + MΨ |P|)/2

Opposite signs earn the smaller magnitude. Equal signs earn zero. Overlap is accounted for, so this is a conservative bound. Two updates need not span an oscillation. [CycleWindow](LightDeflection/CycleWindow.lean) intersects [R−D, R+D] with the previous signed work interval and also bounds the separate amounts supplied and absorbed.

**S2, direction.** H is terminal exterior storage and O is the signed bypass and endpoint correction. [CycleStations](LightDeflection/CycleStations.lean) places the smaller of the net and direct χ flows within D of H − R − max(0,O). Both are positive if

    H − R − max(0,O) > D.

**S1, sustained detection.** Let T = O + the first direct sample and F be the [previous guaranteed late trace magnitude](FIELD_EXCHANGE.md). Put F′ = max(F, |H − R − T| − D). For the existing nonnegative trace cost Lₜ, [CycleSignal](LightDeflection/CycleSignal.lean) proves

    (F′)² / n ≤ Lₜ · afterAt(76,n,m).

Dividing by positive Lₜ gives a lower bound at least as strong as the previous one. At zero cost the defined floor is zero. This calculation excludes first contact.

**What remains.** The sign margin and the intensity floor still depend on the actual evolving fields. Prove that the signed residual stays within the available margin at both stations for all sufficiently large n, and that a positive amount of later intensity survives division by n. The original sufficient S1 count of at least c n fixed-size kicks is also open. A first-contact estimate cannot supply these full-record bounds. No simulation, transport speed or deflection coefficient enters the proof.
