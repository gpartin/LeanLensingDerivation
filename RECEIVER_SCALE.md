# Energy at both receivers and a common travel-time ruler

**The populated control has an exact symmetry between the two measured diagonals.** The χ clock and the same forward recording determine the conversion factors for a resting diagonal probe if the measured time is positive. The two-receiver energy inequality still lacks a uniform positive margin. The bending coefficient is open.

## Both receivers

[ReceiverPair](LightDeflection/ReceiverPair.lean) uses the original 76n updates. Write A for available energy, C for the larger of the two [passage costs](RECEIVER_SCALE.md), and E for the final transverse energy beyond the far detector. E includes both the χ carrier energy and the transverse Ψ motion.

Let W be the signed work beyond that detector, with the reversible endpoint storage included as in [WakeBudget](LightDeflection/WakeBudget.lean). Between the detectors let G equal the accumulated conversion into the carrier minus the energy left in that strip. Thus G equals far flow minus near flow. For station z let P(z) = max(0, O(z) + √(n ε J(z))), where O is the bypass and boundary correction and J is the neighbor drive sum of squares. The required scaled intensity ε is fixed and positive.

    B = W + max(P(2n) + G, P(4n))
    C = A + B − E

The first formula retains the sign of G. If the strip absorbs energy, the measured entry flow exceeds the exit flow and the near detector receives credit. The earlier total energy bound alone loses this information.

Lean proves both identities and the following inequality for every n ≥ 2. Let M be the sum of transverse χ and Ψ kinetic contributions behind the leading edge but beyond the far detector at the end of the window. Let U be 337/2 times the squared χ amplitude at the moving tip.

    C + M + U ≤ A + B,     U > 0,     U → 0.

Both drive denominators are strictly positive at finite resolution, even without assuming a positive flow. The first nonzero contribution to the drive occurs while the local transverse reading is still zero. It cannot certify transport. The proof uses the same launch and the existing front bounds.

**What is missing.** Since A → 10, the exact condition for a common cost ceiling strictly below 10 is that E − B eventually exceed a fixed positive number. This equivalence is `uniformGap`. The lower bound M − B would suffice. Neither signed lower bound has been obtained for this launch. The strict positive U term vanishes. Clock convergence and ordering also remain necessary for this speed argument. No conclusion about stopped light follows from a missing bound.

## Shared ruler

[SharedRange](LightDeflection/SharedRange.lean) works with longitudinal label i₁+i₂ and lateral label i₁−i₂. The reflection i₂ ↦ −i₂ permutes the 18 neighbors with unchanged weights. Lean verifies that it commutes with both coupled updates, preserves the populated zero-source history, and carries the entire pulse and receiver clock readings to the other diagonal. This is an exact comparison for reflected preparations. It does not assert isotropy for arbitrary directions.

Let a = 1/n, h = 1/19, ρ = χref/19, and T the signed, reciprocal transit time between the stations after scaling by a. The measured clock rate of the same zero-source history is ρ at every site and layer. The light shot agrees with that clock before arrival. The two stations are separated by 2n depth labels. Measuring lengths in light-travel time gives

    d = a T / 2       length per diagonal label
    τ = a ρ           time per native time unit
    d / τ = T / (2ρ).

The clock duration per update is τh. The length d comes from the measured time, not a fixed cube width. `sameRange` proves the same relation on the lateral diagonal. `stableScale` proves positive convergence of d/τ under the existing stable and ordered clock hypotheses. These hypotheses remain open.

## Consequence for the coefficient

Take a matter probe on the positive lateral axis, using the negative lateral label as the inward coordinate. Let R be the control charge-center radius at the measurement start in those labels and b the optical offset label. The physical identification requires a translating slow core and an incoming asymptote matching those labels. At positive T, the matched sample uses

    impact = d b
    matter factor = (d R)² d / τ² = d R² (T/ρ)² / 4.

`alignSample` constructs these weights from a compatible finite sample. `uniqueScale` rules out the earlier doubling of just the matter factor. `calibratedSlope` checks the averaged centered acceleration. `staticReading` verifies that a static first-order range correction and a differentiable common clock correction cancel on an exactly resting control. No such cancellation is assumed for a changing delay or an accelerating control.

If Θ is the finite inward angular derivative and Aₘ the native inward acceleration derivative, `fourTest` gives the following exact test at the same source strength derivative

    optical = 4 × material   ⇔   b Θ = R² (T/ρ)² Aₘ.

The 1/4 in the conversion comes from squaring a distance measured over 2n labels. It does not establish Einstein's coefficient. The right-hand identity is unproved. Exact equality at every finite resolution is unnecessary if the scaled discrepancy vanishes in the physical limits.

**Scope.** The finite clock comparison does not establish a surviving forward pulse, a persistent mass calibration, full escape, or the large-distance limit. The sample alignment constrains the units and chart. It cannot certify that the charge center tracks a localized body or that the pulse defines an inertial ruler.

## Reuse and compatibility

Use the working tree on 330cf96f23d1d8394564776c45533498a5e6c3d8 and unchanged lake-manifest.json pins for Maxwell 8ba1c40fa36fa88d01a8c658680f2f33d920c64f, Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, Metric baecb6ed73140d018e817291b609d29e85c48594 and Core 256162ba4119650411258c4776638458ad21a481. Preflight for V405-LENSING-RECEIVER-SCALE-20261219 continuation, 23 local and 20 public checkouts. Reuse planeFirst, stripRecord, outerBalance, trimWork, exactBudget and costTest. Retain common energy outside the far receiver and the signed strip terms. Bound final energy by separating front and interior. Use point_histories, reciprocal, scaledInterval, onsetTime, echoNative and Joint.bodySlope on the actual control, with longitudinal and reflected transverse diagonal labels. Derive the geometric mass weight in travel-time units, keeping calibration hypotheses explicit. Core.clock_acceleration_scaled concerns a clock oscillator, not translation. Metric.Symbolic.clockObstruction and prepared Maxwell solutions give no common physical speed on the populated background. The older detectorLimit and signedCost estimates cannot imply a uniform transmitted pulse.

## Verification

Lean 4.36.0. Both new modules compiled. The single-worker incremental owner audit (python -X utf8 verify.py --old) checked 563 modules, including all 33 new theorems. The 15 pinned revisions passed separate checks.
