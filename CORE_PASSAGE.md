# Did the charge cross the gap?

19 December 2026 · [Lean proof](LightDeflection/CorePassage.lean)

The usual charge center can move a long way if a little charge escapes very far. Count each part of the charge only over the distance between two thresholds. Once it passes the second threshold, traveling another million sites earns no extra credit.

## What the field must do

At every site form W = χ × Ψ using the native complex fields. For each component, the phase current across a link is proportional to the imaginary part of the conjugate product of its two values. If they point in the same or opposite direction in the complex plane, that component carries no current. Even a large change in amplitude makes no difference in this case.

[CorePassage.locked](LightDeflection/CorePassage.lean) proves an obstruction over the entire window. If that phase condition holds on every link where the detector weight changes, the total absolute excess outside the intended start and finish regions, counted at the two endpoints, must be at least the full conserved excess charge. This excludes clean passage for such a window, even if the ordinary center moves. It does not assert that the actual moving launch remains phase locked.

## How much phase difference is necessary?

Let x be the chosen position label, b the first threshold, L the positive gap and N the number of updates after a transient of m steps. Use the same x throughout the window. For the inward coordinate take x = Release.axis. The clipped weight is

    u(i) = min(L, max(0, x(i) − b)).

Let Q be the conserved excess matter charge above the matched zero-source history. Define q as Q minus the sum of two errors. The first is the absolute excess charge initially at x > b. The second is the absolute excess finally at x < b + L. This uses signed matter charge in the continuity law and absolute values in the errors. A positive q certifies at least L q of change in the clipped moment. A nonpositive q gives no such inference.

For each directed link i to j set p = |u(j) − u(i)| times its C19 weight. Sum over the window, the affected sites, all directed neighbors and all three components k. W is sampled on the middle layer of each centered update. With any real multiplier t chosen separately for each term, put

    A = sum p |W(i,k)|²
    G = sum p |W(j,k) − t W(i,k)|².

Subtracting a real multiple leaves the current unchanged. Setting t = 1 measures ordinary spatial differences. Projecting onto the real line through W(i,k) removes the contribution from a change of amplitude. Links entirely before or beyond the interval have zero weight.

For the actual two-site launch, any amplitude and either sign of the push, [passage](LightDeflection/CorePassage.lean) proves

    (6859 L q)² ≤ A G     whenever q ≥ 0.

The factor 6859 is 19 times 361 from the centered time step and the existing area current. The proof sums the signed continuity equation before using a quadratic bound. Backtracking remains in the calculation.

If q ≥ q₀ > 0, L/N ≥ v > 0 and A/N ≤ B with B > 0, [floor](LightDeflection/CorePassage.lean) gives

    G/N ≥ (6859 v q₀)² / B.

Consequently, vanishing G/N excludes sustained passage at a fixed positive label speed with bounded A/N and positive retained charge. This holds even for changing windows and refinements. It supplies no uniform floor when the prescribed speed tends to zero. It does not identify label distance with measured distance.

## Remaining question

Do the actual free χ and Ψ dynamics maintain the required phase differences with the correct sign and a localized moving charge after launch? The inequality gives a necessary condition. Large G alone could come from oscillations that send charge in both directions. Neither a positive gravitational calibration nor a numerical lensing coefficient follows from this bound alone.

## Verification

Local main at `284352eb7b57443b422104886e9e9c8839aa8028` plus the working tree. The later upstream change `5b8cdd4` added only research and sponsor links. Existing local README edits were preserved. Public discovery found no theorem changes. The proof reuses Matter.flowArea, momentStep, bodyConserved, pairDressed, chargePair and PairReflection.productCost and squarePrice. No change to the equations, initial data or dependency pins. No simulations.

The incremental audit passed for 577 modules including 11 new theorems, with 15 pins checked separately.
