# What remains after the Maxwell pulse passes

[Lean proof](Checks/LateSettle.lean) · [Pulse entry](PULSE_ENTRY.md)

## Result

The final two readings can retain a memory of the earlier forces. The equations determine that memory exactly. A small value in a late reading can still matter because the formula multiplies it by the number of elapsed steps. A bounded history guarantees a limit for one part of the measurement. It does not guarantee that the final angle settles or that it points inward.

## Exact finite record

Use one flight, matched control and source derivative at zero. For an observation at step N, normalize each plane by its own control energy at N. Use the incoming slope minus outgoing slope with the original offsets and separations. Include the physical multiplier c = (b/μ)/h once. Keep those weights fixed when inspecting the history for N. A different observation cut recalculates all four denominators. Physical readings require all four energies positive.

After this projection, H(k) is the first time moment of the signed force contrasts through k steps, J(k) is the difference of the two time-diagonal field products, and S(N) is the stored squared-amplitude difference from the last two layers. H and J refer to the same record and weights. The motion of the receiver screen adds no term because the amplitude outside the earlier reach vanishes. The two prepared layers have zero source derivative.

    H(0) = J(0) = 0
    H(k+1) − H(k) = (k+½) [J(k+1) − J(k)]
    A(N) = c turn(N) = S(N) + N J(N) − H(N)

These are theorems origin, projectedStep and exactTurn. They use BondCancellation.step and timeMoment, Carrier.silent, OpticalReflection.netSlope and PulseFlyby.nativeMoment. No separation into two freely propagating tones is assumed.

Write d(k) = 1/(k+½) − 1/(k+3/2). Theorems recover and interaction give

    J(M) = Σ[k<M] d(k) H(k+1) + H(M)/(M+½)
    A(N) = S(N) + N Σ[k<N] d(k) H(k+1) − H(N)/(2N+1).

These identities need no late-time approximation. They include all returns through the specified cut. The last term is small only with a suitable bound on H.

## How it can settle

The weights d(k) are positive and sum to 2. For fixed N and its four weights, if |H(k)| is bounded for all k, residual proves

    J(M) → D = Σ[k≥0] d(k) H(k+1).

Even an oscillating bounded H gives this limit. If every H(k) from N onward lies between l and u, driftBound gives the sharp interval

    S(N) + N D − u ≤ A(N) ≤ S(N) + N D − l.

This retains a nonzero D. D depends on the normalization at N. It cannot automatically be treated as a constant as N changes. Bounding the history between two numbers does not imply D vanishes. For example, in the scalar recurrence alone a history equal to a constant h from step 1 on gives D = 2h. This illustrates why the cancellation needs proof and makes no claim about which histories the Maxwell launch realizes.

There is a finite alternative. If two later values of N J bracket zero within ε, and S(N) − H(k) stays in [l,u] from N through the later sample, trap places A(N) in [l−ε,u+ε]. Both returns and cancellations are allowed. This uses no infinite-time assumption at fixed mesh.

## What is still open

FieldBand accepts either estimate. The field inequalities must hold for every sufficiently late physical cut and then every sufficiently fine mesh at that cut. The auxiliary series above bounds a finite reading. It does not exchange the physical limits.

* settling proves FlightAudit.LateControl if the intervals shrink to a common value at fixed impact. Given fixed-time refinement, value then proves the completed turn in the same units.
* complete gives an interval when the first two limits exist. coefficient squeezes the large-impact limit along a clock-aligned family if the bounds converge together. The number four is never inserted.
* For the actual populated tandem launch, positivity of the four late control energies and the uniform signed bounds on S(N) + N D − H(k), or the finite alternative, remain unproved. Fixed-time spatial reconstruction in PulseEntry does not supply these estimates or fixed-time mesh convergence. The full-pulse sign and coefficient remain open.

Run `lake env lean Checks/LateSettle.lean` after building the prior local checks. This standalone check is separate from the owner audit. No simulation.
