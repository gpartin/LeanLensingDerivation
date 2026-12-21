# Which χ–Ψ energy survives the interaction?

One piece of the exchange cancels exactly over the whole pulse. It leaves a nonnegative mixed term in the endpoint bound. We still lack a uniform positive lower bound on the energy delivered by the populated launch. The calculation also isolates a possible failure of the receiver estimate even if the field energy stays positive.

[Lean source](LightDeflection/ReturnedLoad.lean) · [Previous endpoint bound](STORED_PULSE.md) · [Receiver definitions](RECEIVER_SCALE.md)

## Exact cancellation

We use the original populated, source-off shot at refinement n, cuts 2n and 4n, and N = 76n updates. At one site let x and y denote the complex transverse χ and Ψ components. A prime means the next update, and Δ means next minus current. Put c = |x|², p = |y|² and q = β conj(α), the unit relative rotation already used in the phase calculation. The local restoring coefficients are a = loadC and b = loadP.

The earlier [loadSplit](LightDeflection/LoadCancellation.lean) separated a reversible part from the changes in both loads. It used an unrotated Ψ difference. The proof of `rotateStep` corrects this by the exact difference of two squared jumps. The necessary jump in Ψ is Y = conj(q)y′ − y. The χ jump is X = x′ − x.

    S = (2pc + p²)/4
    J = (Δa |X|² + Δb |Y|²)/4
    residualWork = ΔS + crossLoad − J + linkAt

Here crossLoad pairs the change in the remaining restoring coefficients with the average of the transverse powers, with the normalization from loadSplit. It includes the radial χ well. The link term pairs the actual axial departures from the reference phase advance with the transverse fields through [factorC and factorP](LightDeflection/CycleResidual.lean). The signs of the last three terms are retained.

At every depth past the cuts the initial transverse fields vanish. Summing `returnedStep` cancels all intermediate values of S. Theorem `returnedSum` gives the final S plus the sum of the three signed terms above. The number of updates does not multiply the endpoint S.

## Where the last S goes

Subtracting the final S from the stored energy removes p from the χ amplitude weight and c + p from the Ψ amplitude weight. Write aₑ = a − p and bₑ = b − c − p. The additional mixed term

    nextShare = [p |x′|² + (c + p) |y′|²]/4

is nonnegative without a small-field assumption. Let t be the total squared axial amplitude. The proof retains the previously derived nonnegative spatial link squares and exact boundary difference. With P the [two-layer power](STORED_PULSE.md), define

    w = min(aₑ/4, bₑ/4 − (361/2)(1 − Re q),
            337/2 − a/4 − 9t/361, 361/2 − b/4 − 9t/361)
    freeStore = w P + nextShare + areaLinks
    freeDebt = max(0, 10 − w) P

In particular `noDebt` proves zero deduction wherever aₑ ≥ 40, bₑ ≥ 200, a ≤ 480 and b ≤ 480. These are sufficient local conditions. No claim is made that the actual fields stay inside them.

Let U be the signed sum of crossLoad − J + linkAt over the exterior during the pulse, plus phase crossing at 4n, minus the final spatial rim there, plus the larger receiver deduction including transfer between the cuts. Then `freeReceivers` and `freePower` give, for every n ≥ 2,

    10 Σ P − Σ freeDebt − U ≤ Σ freeStore − U ≤ excessStore
    worstCost + Σ freeStore − U ≤ available.

All sums on this display are taken on the final exterior from 4n through 2N + 2. The factor 10 here comes from a local lower weight. It is independent of the earlier limit of available energy. A fixed positive lower bound on the left for some positive intensity target would give both later intensity floors and both positive flows by `freePassage`. Repeated energy exchange can still affect U.

## Exact test without a chosen intensity

For each cut z let F be the signed net flow across it. Let T be the direct part passing through the site after accounting for links that skip the site and the change of boundary inventory. Let D be driveSq, the sum of squares of the actual two-step neighbor changes driving the site. In terms of transverse χ,

    h(k,z) = 8[x(k,z−1) − x(k+2,z−1)] + x(k,z−2) − x(k+2,z−2)
    D = Σₖ |h(k,z)|²
    T = Σₖ Re(x(k+1,z) conj(h(k,z)))
    stationFloor = min(F, T/(1 + √(n D)))
    jointFloor = min(stationFloor at 2n, stationFloor at 4n)

The two sums run from k = 0 through N − 1. The existing [cut identity](LightDeflection/CutTrace.lean) gives the formula for T.

For every r ≥ 0, `jointTest` proves that jointFloor ≥ r exactly when excessStore at intensity r² is at least r. Theorem `uniformTest` then proves equivalence between a fixed positive lower bound for jointFloor under refinement and the existence of a fixed positive intensity target with a common cost ceiling strictly below 10. The normalization only tests existence of such a target. It does not set the brightness or the dynamics.

**If T is bounded above by M at both cuts**, `boundedCriterion` gives an exact two-part test for that same common ceiling.

1. At target zero, excessStore must stay above a fixed positive number. This requires both net and direct flow to survive at each cut.
2. The products n D must stay bounded at both cuts.

Necessity follows from `necessaryScale`. A floor r > 0 forces n D ≤ (M/r − 1)². Conversely, if the zero-target margin is at least d > 0 and n D ≤ C at each cut, `fromZeroCost` gives a joint floor d/(1 + √C). This direction does not require bounded T. A zero target appears only in the intermediate test. The resulting intensity target is strictly positive.

Thus, with bounded direct flow, a persistent nonvanishing sum of squared neighbor changes at even one receiver would rule out this cost certificate. That would not by itself rule out physical transmission. When T grows, the unrestricted jointFloor test applies instead.

## What remains

Neither the signed exterior surplus nor the required scaling of the coherent receiver response has been bounded uniformly for this actual launch. The cancellation removes a specific repeated loss from the accounting. It does not control the changes in the other components or how closely the remaining drive follows the wave. The test above specifies their required relative size without presuming T bounded. Timing, slow-body calibration, optical escape and the coefficient remain unresolved.

## Reuse and scope

Continue V405-LENSING-STORED-PULSE-20261219 on 330cf96f23d1d8394564776c45533498a5e6c3d8 plus the local working tree. Unchanged pinned LeanMetric baecb6ed73140d018e817291b609d29e85c48594, Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, Maxwell 8ba1c40fa36fa88d01a8c658680f2f33d920c64f and Core 256162ba4119650411258c4776638458ad21a481. The argument uses Dynamic.loadSplit on the same v40.5 complex plane history at actual receiver depths. It reuses factorC, factorP, areaSquares, mixedBound, motionBound, phaseFormula, uniformGap, costBound and oneReceiver for the full 76n window. Lorentz native_axial_light_energy_balance is an unforced real axial spring, DarkMatterReview.combinedSurplus is a finite compact launch, and noPositiveRate and stored_without_transport caution against inferring pulse transport from a mode or stored energy. None supplies this uniform estimate. Discovery checked 23 local checkouts and refreshed public providers. No simulations.

## Verification

Lean 4.36.0. The new module compiled. The single-worker incremental owner audit (python -X utf8 verify.py --old) checked 565 modules, including all 22 new theorems. The 15 pinned revisions passed separate checks.
