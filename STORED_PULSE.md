# How much energy can the two receivers count?

**Lean gives a lower bound for the original populated launch at every refinement n ≥ 2. Whether the bound stays positive is open.** At a turning point a wave can have little motion and a large displacement. The earlier estimate could miss that part of the wave. The new estimate counts both kinds of energy, with explicit deductions for changing fields, work during the pulse and passage across the receiver boundaries.

[Lean proof](LightDeflection/StoredPulse.lean) · [Two receivers and shared units](RECEIVER_SCALE.md)

## What must survive

Use the same source-free populated control as before. The two cuts are at depths 2n and 4n. N = 76n is the last update in the measurement window. Sum over depths 4n through 2N + 2 at that time. The endpoint formula also uses the next layer to measure motion.

Let P measure the transverse wave and D measure the larger change of the two local restoring coefficients from their reference values. U is the signed work and boundary remainder defined below. H is the larger receiver deduction, including conversion between the cuts. For a fixed positive intensity target ε, define

    Q = (55/4) Σ P − (11/40) Σ (D P) − U − H.

Theorem `bothReceivers` proves

    Q ≤ excessStore
    worstCost + Q ≤ available.

This is unconditional. Both receiver costs use the same Q. Theorem `storagePassage` proves that **if Q stays above a fixed positive number for all sufficiently large n**, then both late intensity readings stay positive on the required scale and both cuts have positive net flow. The hypothesis is still open. Failure of this sufficient test would leave the exact surplus test available.

For Σ P > 0 the first two terms combine to (11/40) Σ P times (50 − Σ(D P)/Σ P). Thus a pulse-weighted mean change below 50 makes this part positive. The value 50 is arithmetic from the estimate. It is neither a fitted parameter nor a claim about the actual pulse. Even a positive result here can vanish under refinement or be outweighed by U + H.

## Local calculation

At one depth let x and y be the transverse χ and Ψ amplitudes, r and p their axial components, and primes denote the next layer. The known background phases α and β give a unit relative phase q = β conj(α). Removing that rotation from the next Ψ sample avoids counting the reference rotation as a wave disturbance. Theorem `turnFloor` proves Re(q) > 4/5.

    X = x′ − x                     Y = conj(q) y′ − y
    P = |x|² + |x′|² + |y|² + |y′|² + |X|² + |Y|²
    a = loadC                      b = loadP
    t = |r|² + |p|² ≤ b            D = max(|a − A₀|, |b − B₀|)

Here a and b are the full χ and Ψ restoring coefficients from [SupplyField](LightDeflection/SupplyField.lean). A₀ and B₀ are their populated reference values. No replacement of the evolving fields by the reference is made.

For f = p x − r y and g = p x′ − r conj(q) y′, the projected stencil has weights 8 at each offset ±1 and 1 at each offset ±2. Write L for the positive depth Laplacian, ⟨ , ⟩ for the real inner product and F(z) = |f(z)|². The exact identity `areaSquares` is

    R(z) = [8(F(z) − F(z−1)) + F(z) − F(z−2) + F(z+1) − F(z−1)] / 722
    ⟨L f(z), g⟩ / 361 = Σⱼ wⱼ |g − f(z+j)|² / 722
                          + R(z) − R(z+1) − (9/361) |g − f(z)|².

The link squares are nonnegative. The existing [two-channel identity](LightDeflection/WakeSquare.lean) bounds the last squared difference by t (|X|² + |Y|²). Adjacent R terms cancel in the sum. Finite propagation removes the remote boundary. R(4n) remains signed.

Completing the local squares in `chiSquare` and `psiSquare` gives four weights. A common lower bound is their minimum

    w = min(a/4, b/4 − (361/2)(1 − Re(q)),
            337/2 − a/4 − 9t/361, 361/2 − b/4 − 9t/361).

Theorem `rowStored` bounds joint energy plus the phase endpoint correction below by w P plus the link squares and R(z) − R(z+1). This combination comes from the work identity. It has no independent conservation assumption.

At the reference, `referenceMinimum` gives w = A₀/4 > 55/4. For the evolving fields, `debtBound` limits the loss in this estimate to (11/40) D P. A change where P is zero costs nothing in this term. Separately, `withinBand` proves w ≥ 10 when 40 ≤ a ≤ 480 and 200 ≤ b ≤ 480. The main bound requires no such band.

## Work during the pulse

Apply the signed identity `phaseFormula` from [CycleSum](LightDeflection/CycleSum.lean). It moves the phase endpoint correction into the squares above. With sums over updates 0 through N − 1 and the existing exterior work region,

    U = Σ phasePass(4n) + integralOn(residualWork) − R(4n)
    H = max(penalty(2n, ε) + transferLoss, penalty(4n, ε)).

The first term in U tracks the phase correction crossing the cut. The second measures work left by changes in the loads and axial fields relative to their reference rotation. The last accounts for links crossing the near edge of the exterior. The signed transfer in H is far flow minus near flow. These quantities can reinforce or reduce the available margin. They were retained in the estimate.

## Implications for the measurement

The next mathematical requirement is to control the net surviving margin uniformly in n. In particular, [factorC and factorP](LightDeflection/CycleResidual.lean) give the exact load and axial changes entering the work term. Changes correlated with the pulse matter here. A lower bound on energy held at one time alone cannot determine passage.

The [common scale calculation](RECEIVER_SCALE.md) still requires a stable measured lag. It reduces the coefficient test to b Θ = R² (T/ρ)² Aₘ in the physical limits, using the optical offset b there, unrelated to the local load b above. This estimate supplies no equality between the light response and the slow-body acceleration. The slow-body calibration, optical escape and limiting ratio remain open.

## Reuse and compatibility

Continuation of V405-LENSING-RECEIVER-SCALE-20261219. Local 330cf96f23d1d8394564776c45533498a5e6c3d8 plus the working tree and unchanged pins. LeanMetric baecb6ed73140d018e817291b609d29e85c48594 supplies reference_data and reference_rotors. Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d and Maxwell 8ba1c40fa36fa88d01a8c658680f2f33d920c64f remain pinned. The proof reuses Receiver.phaseFormula, phaseSaved, channelSquares, motionBound, trimWork and uniformGap. The vacuum axial energy flux in Lorentz and a finite compact DarkMatter calculation do not control a populated full pulse. The plane-mode noPositiveRate and stored_without_transport warnings exclude inferring transmission from storage alone. Search covered 23 local and 20 public checkouts. No simulations.

## Verification

Lean 4.36.0. The new module compiled. The single-worker incremental owner audit (python -X utf8 verify.py --old) checked 564 modules, including all 22 new theorems. The 15 pinned revisions passed separate checks.
