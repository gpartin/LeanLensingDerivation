# Can the light and matter results be combined?

**Yes, for finite weak responses. The coefficient remains undetermined.** The new calculation measures the change of the beam relative to where it enters each detector pair, then subtracts the response of the matter probe. The calculation works for any candidate coefficient. A common source alone does not pick four.

## 1. What the forward pulse has to deliver

Use the original populated source-free shot with 76n updates and stations at depths 2n and 4n. In [ForwardProjection](LightDeflection/ForwardProjection.lean) let F be signed net carrier flow, O the flow through links that skip the receiver plus the boundary term, and D = F − O. Let J be the sum of squared changes of the neighboring χ combination in [CutTrace](LightDeflection/CutTrace.lean). When F and D are positive, J is strictly positive too. Completing the square gives the best bound in the existing single-parameter family

    collected intensity ≥ D² / (n J)
    gap to any old trial t = (J/n) (t − D/J)².

The sign check comes first. Squaring a negative transfer would give a spurious detection. This estimate measures a component of the signal. Failure of the estimate would leave other components possible.

Let R denote retained carrier energy upstream and W the signed energy supplied there. The [existing launch budget](LightDeflection/BudgetFade.lean) gives Aₙ → 10. This number includes the sharp launch edge. For ε > 0 define

    cost = R − W + max(0, O + √(n ε J)).

Theorem `costTest` gives an exact equivalence. The cost is below Aₙ precisely when F > 0 and D > √(n ε J). This uses the full record. No reversed launch enters. If both stations' costs eventually stay below a common bound strictly under 10, their later scaled readings are eventually at least ε/2 and both flow signs hold. With the [existing clock conditions](LightDeflection/TimeRule.lean), `launchPassage` also yields a positive limiting coordinate speed.

**Open.** The earlier total budget controls energy on the entire domain. It does not locate that energy at either receiver or bound O and J. No uniform cost margin or timing convergence has been proved. The identification with escaping radiation and physical ranging still requires the wave standard. A proposed upper bound under 10 is sufficient here and is not a necessary condition on all light propagation.

## 2–3. One comparison from the two histories

For the symmetric light shot use a strip between each ordered pair of detectors. At each site subtract the current entrance center from the sideways coordinate. [JointStrip](LightDeflection/JointStrip.lean) proves that the resulting strip sum is exactly

    Σ sites [centered coordinate × (final energy − initial energy − work)
             − sideways transport]
    = (entrance center − exit center) × signed exit flow.

The sideways transport is half the sum over directed bonds of sideways displacement times cumulative signed flux. All quantities use the transverse carrier. Work includes exchange with the other fields. Contributions beyond the two planes cancel in the difference of the crossing moments. Centering still requires the entrance measurement. This identity allows unequal signed flows at the two planes.

Divide by the control exit flow and the plane separation to obtain P for each strip. Reflection places both control centers at zero. Consequently the derivative of P is exactly minus the derivative of the measured direction in radians. No small-angle approximation at nonzero source is required.

For the matter record, let Q(s) be total excess charge, M(s) the mean inward charge-center acceleration and s the native source strength. Use the [existing endpoint cancellation](LightDeflection/JointMatter.lean) to get

    B(s) = Q(s) [M(s) − M(0)] / Q(0).

This keeps the normalization derivative and has the same slope at zero as M. For calibrated impact b and matter conversion m, the resulting single record is

    H(s,c) = b [P_out(s) − P_in(s)] − c m B(s)
    H(0,c) = 0
    H′(0,c) = optical response − c × matter response.

Here c denotes a trial coefficient, distinct from signal speed. A positive H′ at c = 4 would indicate greater bending at that cutoff only. No sign was assumed. The beam and probe are distinct preparations on the same source family.

## 4. What would settle four

Theorem `fromStrips` applies the existing [ratio theorem](LightDeflection/JointLimit.lean). At each matched observation i, gᵢ converts the source derivative to common physical units. Sufficient small-source estimates are

    |gᵢ mᵢ Bᵢ(s) − K s| ≤ eᵢ |s|        K > 0
    |gᵢ Hᵢ(s,c)|         ≤ dᵢ |s|        eᵢ, dᵢ → 0.

They would give both limits and the ratio c. The source neighborhood may shrink with i. The mathematical theorem takes a filter as input. The physical interpretation assumes the weak derivative first, refining at fixed calibrated geometry, including the entire encounter and post-transient slow motion, then comparing distant observations. The finite detectors must describe the escaping beam and the translating body. The theorem does not establish these facts.

**Why the algebra stops.** The two estimates are unproved for the physical probes. Theorem `calibrationRequired` shows that the present finite sample assumptions permit doubling the matter scale without changing any fields or the optical response. For nonzero matter response the original and doubled inputs cannot both give four. This is a check on missing calibration in the interface. It does not disprove four for physically matched rulers. The earlier 34.29% protected-link response cannot supply the slow-body limit.

## Reuse and proof design

The 23-checkout local preflight and refreshed 20-checkout public search used the goal "Forward transmission signed crossing lower bound speed populated pulse and combined matter light response discrepancy leading weak coefficient ratio". Work follows V405-LENSING-FORCE-INTERFERENCE-20261219, V405-LENSING-JOINT-RATIO-20261218 and V405-LENSING-WAKE-ENERGY-20261218.

Use the local working tree based on 330cf96f23d1d8394564776c45533498a5e6c3d8. The [manifest](lake-manifest.json) pins Maxwell 8ba1c40fa36fa88d01a8c658680f2f33d920c64f, Metric baecb6ed73140d018e817291b609d29e85c48594 and Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d. The newer public Maxwell radiation theorem constructs prepared vacuum modes. Its background differs from Stage2.history even at zero strength. Metric symbol limits and the short pulse counterexample in PairScope do not supply populated transmission. JointTest rules out dropping nonrotating motion from the carrier flux. Keep the complex two-layer C19 dynamics, the prescribed clocks and the charge normalization derivative.

* Reuse Receiver.certRead, twoFlows, lateFloor and repeatable. Optimize the direct flux bound on the forward recording without introducing a second launch. Check the sign before squaring. Test the bound at both depths and retain the timing assumptions.
* Reuse Joint.matchMean, bodySlope, planeEq, centerSlope, jointSlope and ratioLimit. Express the change of angle as accumulated changes of the transverse slope, cancel common drift and compare with the centered matter endpoint numerator. Seek a bound on their difference before taking any far limit. Keep the coefficient arbitrary until the comparison.
* Guard against vanishing flow and check sensitivity to a drift of the beam and to source units. Keep finite identities distinct from uniform estimates and check whether the existing sample assumptions alone can force the ratio. No simulations or change of preparation.

## Verification

Lean 4.36.0. Both new modules compiled. The single-worker incremental owner audit (python -X utf8 verify.py --old) checked 561 modules, including all 23 new theorems. The initial parallel build hit a Windows resource limit. The 15 pinned revisions passed separate checks.
