# Accumulated forces at the fourth receiver

[FourthForce.lean](Checks/FourthForce.lean) uses [InverseLight](Checks/InverseLight.lean) and [LateSettle](Checks/LateSettle.lean) on the same fixed lattice. No approximation to the wave, truncation of its history or restriction to a polarization branch enters the identities.

**The outcome for the populated Maxwell flight is open.** The unconditional finite identity and the conditional late-time results have different scopes.

## What cancels

At receiver e, let M be the signed source derivative of the transverse moment, S the terminal storage term, J the antisymmetric product of neighboring fields and H the signed, time-weighted sum of the χ–Ψ force contrasts. S, J and H include the same plane weights and source derivative as M. For every cutoff N the existing equations give

    M(N) = S(N) + N J(N) − H(N)
    H(n+1) − H(n) = (n+½) [J(n+1) − J(n)]

The new finiteSum theorem applies that recurrence at e before any division by flux. Let w(n) = n+½ and d(n) = 1/w(n) − 1/w(n+1). With H bounded define

    D = Σ[n≥0] d(n) H(n+1).

The weights are strictly positive. The exact identity in mean yields the bound in sharp, for every real a,

    |M(N) − S(N) − N D + a| ≤ sup[m≥N] |a − H(m)|.

Thus when H tends to a, M − S − N D tends to −a. No rate of convergence is required. For bounded H alone, (M − S)/N tends to D.

## When a coefficient is possible

Let R be InverseLight.required, calculated from the first three readings, the fourth flux, the receiver geometry and the clock. Suppose S − R and the fourth flux settle to finite values t and E, and late records are measurable. If H is bounded, any finite coefficient requires D = 0. Theorem bothSigns shows that a nonzero H must take both signs. This concerns the cumulative signed force moment, not the direction of the light at every update.

If H tends to a, E is positive and D vanishes, the late clock-normalized response is exactly

    C = 4 + (a − t)/(E × outgoing separation × clock response).

The 4 here entered through R. Theorem family proves that, under these settling and measurability hypotheses, the native test across an outer family passes exactly when D vanishes at every sufficiently late family member and the normalized mismatch tends to zero. The family must supply the intended impact and receiver geometry. A small nonzero D does not suffice in this order of limits.

## Evidence boundary

ReturnBound.allFour gives energy in downstream volumes including the medium contribution. It does not prove positive settled net crossing. PulseResponse.detector gives a derivative for finite records. Neither supplies the history limits, exact drift cancellation or the normalized mismatch for the populated tandem preparation. No result here independently converts clock response to GM/c².

Local base 284352eb7b57443b422104886e9e9c8839aa8028. Local discovery and cached public search. No dependency changes.
