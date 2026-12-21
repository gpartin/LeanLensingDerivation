# A test for runaway growth in the freely moving probe

**The two-site probe cannot keep a uniformly bounded on-site potential over the full disturbance if |a| ≥ 12.** This holds for every real push, however small, in either direction. It also holds at zero push. The previous [single-component estimate](STABILITY.md) covered |a| ≥ 19 under a small-push restriction and gave a stronger growth rate there. Both numbers are sufficient thresholds. Neither selects the physical preparation.

[Lean derivation](LightDeflection/Escape.lean)

## A test at every layer

Write D for the sum of squared magnitudes of the three complex χ components at one site and P for the same sum for Ψ. Define the dimensionless diagnostic

    b = max(D / 748, P / 1475).

The denominators are convenient bounds proved from the equations. They do not enter the action, the launch or the conversion to observer units.

Start with a finite disturbance of the zero-source populated history with b ≤ 1 at every site on layer 1. From layer 2 onward, a uniform upper bound on the on-site potential over all sites and layers exists **if and only if** every b stays strictly below one. This is Escape.boundedIff. The reverse direction gives the explicit potential bound 1,145,008. It bounds a local value, not a sum over space.

If a site reaches one, after n more steps some site has b at least 1.01ⁿ. This is Escape.firstHit. At a current peak B ≥ 1 with the preceding layer bounded by B, the very same site must exceed 1.01 B on the next layer. The largest site can then change. Finite propagation gives an attained maximum since the exterior has b below one.

## Why the neighboring fields cannot suppress the peak

Project both native centered update equations onto the current complex vectors and take real parts. The area term in both projections contains the same real pairing of W = χ ∧ Ψ with its directed Laplacian. Completing the square gives

    Re ⟨x, x − y⟩ ≥ −|y|² / 4.

Apply this to W along each link. The sum of the stencil weights is 24 and |W|² ≤ DP. If the current layer has b ≤ B, the area pairing is therefore at least −6 (748 B)(1475 B). The direct spring pairing is nonnegative at a χ density maximum. The sixth-power well obeys w(748 B) ≥ 1530 B for B ≥ 1. The projection onto the previous and next vectors is bounded using their squared lengths. Substitution rules out a next value at or below 1.01 B in both cases, whether the maximum came from χ or from Ψ.

## The actual launch

The existing preparation matches the phase charge by increasing the longitudinal regulator magnitude to H = Stability.headroom. At layer 2 the two sites have D = a² + H². The driven site has P = 4 U bath (1 + v²) ≥ 161 and maximizes both D and |W|². Here U is the squared sine of the reference matter phase step and v is the signed push. Both spatial pairings have favorable signs there. The χ projection on the previous layer is at least 328.

If D ≥ 699, then w(D) ≥ 778. The projected equation forces b ≥ 1 at layer 3, even if the first crossing happened earlier. Since H ≥ 23.6, |a| ≥ 12 suffices. Escape.failure proves that on arbitrarily long windows both the local potential and native energy eventually exceed any prescribed bound at some common site. The proof allows changes in location and push across refinements and includes fixed launches.

## Consequence for four

This removes a range of preparations from any calibration requiring a uniformly bounded free disturbance. It does not show where the growing site lies relative to a moving core. A core-only measurement would have to control the effects of any excluded growth. At smaller amplitudes an initially subthreshold state can still cross later. No stable translating family with a positive limiting response has been proved here. The actual matter calibration and the matching optical response remain open.

## Verification

Owner 330cf96f23d1d8394564776c45533498a5e6c3d8 plus local working tree. Reused Stability.chiStep, psiStep, atPair, the launch phase and charge data, Matter.areaGap, areaPair, phasor, followPair, offPair, noOuter, Carrier.total, Transport.weightPos and the finite support results. Checked local and refreshed public discovery. Scalar finite-time transfer, periodic Dirac data and the separate dark-matter receiver do not establish the needed nonlinear control. The incremental audit passed on 575 modules including 34 new theorems. All 15 dependency pins passed. No simulation or change to the action.
