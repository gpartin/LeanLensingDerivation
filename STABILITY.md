# A fixed two-site launch can become unstable in the free control

**A positive charge with arbitrarily slow initial motion does not guarantee a usable test body.** For the fixed large transverse amplitudes below, the largest χ component at least doubles on each later update. The native clock, on-site potential and local energy become unbounded somewhere in the perturbed region. This happens at zero source, before taking a gravitational derivative.

[Lean proof](LightDeflection/Stability.lean) · [Earlier varying-amplitude test](MOBILITY.md)

## Which preparations does this exclude?

Use the existing two-site launch with transverse amplitude a and signed drive v, on the populated zero-source history. The launch adds a longitudinal χ correction to match charge. At layer 2 the χ components on the pair have magnitudes |a|, 0 and H, where

    H = χref + bath S / (χref Im α) ≥ 23.6.

Here S is the sine of the ambient matter phase step and α is the regulator rotor. The following are sufficient conditions

    |v| ≤ 1/4,       a² + H² ≥ 915.

They include every |a| ≥ 19. The number 19 in this inequality is a convenient sufficient amplitude. The action does not require choosing it for a moving probe. Nor is 915 a claimed sharp threshold. The charge is positive and independent of a. For each such fixed a, a sufficiently small positive v gives a strictly positive control speed below any prescribed positive tolerance at the first push. Both parameters can then remain fixed through refinement.

## Why the instability persists

Let R bound the magnitude of every complex component of both fields on two consecutive layers. Suppose R ≥ 23 is attained by a χ component on the newer layer at a site of χ density D ≥ 915. This condition holds with R = max(|a|, H) at the specified launch. The C19 weights sum to 24. Each exterior product component is bounded by 2R², each component of its stencil by 96R² and each corresponding adjoint term by 192R³. The direct χ stencil is bounded by 48R. These are worst-case bounds allowing arbitrary relative phases.

The exact on-site restoring coefficient w(D) = 3(D − 361)⁵ / 19⁸ obeys w(D) ≥ 10D in this range. Isolating that term in the centered update gives a common comparison value

    E(R) = (361 + 7.1 R²) R / 361 ≥ 2R.

Every new Ψ component has magnitude at most E(R). The new χ magnitude at the previous peak component is at least E(R). This retains the direct spring, the full χ–Ψ interaction and the previous-layer contribution. The finite propagation theorem gives a maximum on the next layer because the undisturbed bath has component magnitudes below 16. The next maximum again satisfies the growth conditions. Induction gives

    max over i,k |χ(n + 2, i, k)| ≥ 2ⁿ max(|a|, H).

The maximizing site can change. This is a statement about a spatial maximum, not the path of a charge center. The proof neither assumes an energy conservation law for the time step nor uses simulation.

## What the result decides

For any sequence of positions with observation times tending to infinity, the same fixed a suffices. The drive may be fixed or may vary within its bound. At some site in each sufficiently late record the native clock, on-site potential and Stage2.nativeEnergy simultaneously exceed any fixed bound. This is incompatible with uniformly bounded fields or local energies for the full prepared disturbance. It does not establish growth at a chosen detector, pinning of the center or a signed weak acceleration.

No inference of stability follows below the threshold. A fixed localized probe with a smaller transverse component still requires its own long-time estimate. The result cannot exclude four for all admissible matter and light preparations, and it cannot establish four. The physical comparison remains open.

## Verification and reuse

Local 330cf96f23d1d8394564776c45533498a5e6c3d8 plus working tree. Reused followPair, freeSpeed, chargePair, the reference rotors, environment, forced, footprint, Carrier.total, Transport.weightPos and the native Gravity clock and energy. Reviewed local and refreshed public discovery. The axial frozen-moment result and spatially uniform area counterexamples have different hypotheses. The earlier amplitude argument changed the launch with the window. The present instability bound works with one fixed launch. The incremental owner audit passed for 572 modules including 34 new theorems. All 15 dependency pins passed separately.
