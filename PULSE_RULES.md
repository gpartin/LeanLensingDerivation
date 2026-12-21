# Local rules for signal survival and a repeatable transit time

[Preparation](RECIPROCAL_SIGNAL.md) · [Previous transmission proof](SEVEN_TRANSMISSION_RULES.md)

[PulseRules.pulseRules](LightDeflection/PulseRules.lean) proves a sufficient set of rules for both receivers to retain a nonzero late reading, both cuts to register positive net and direct carrier flow, and the transit estimate to converge to a positive finite coordinate speed. The hypotheses on the actual pulse are open. A positive integrated flow can be arbitrarily small or temporarily reversed. This is not yet an identification of a propagating radiation packet or a physical ruler.

This continues V405-LENSING-TRANSMISSION-RULES and V405-LENSING-RECIPROCAL. The calculation keeps the v40.5 directed C19 area and spring action, the same two native fields, the source-free populated exterior and the predeclared D = 76 acquisition. No simulation or fitted speed enters. Fix n > 0, a = 1/n, N = 76n, and m = n at A or 2n at B. Depth is z = 2m at either receiver. Sample k reads the state on layer k+1.

## What needs to be shown for the fixed shot

| Rule | Quantity to bound using the update equations | What follows if it holds |
| --- | --- | --- |
| S1 | At each receiver, at least c n post-contact updates have a residual force of size at least b, with fixed b,c > 0 for all sufficiently large n. The two receivers may use different bounds. | A positive lower bound on both later intensity sums divided by n. A lower bound on the mean squared force also suffices. |
| S2 | At each cut, the total forward correlation exceeds the endpoint and bypass correction. | Positive signed χ carrier transfer both across the plane and through its directly sampled part. |
| T1 | Compare all sufficiently fine pairs of resolutions on a shared time grid. The average absolute difference in the signed weighted ticks must approach zero. | The two-station lag difference converges without specifying its limit. |
| T2 | The total contribution of ticks that shorten the delay must eventually stay below the clean onset gap by a fixed amount. | The limiting travel time is strictly positive. |

S1, T1 and T2 are sufficient tests. S2 is an exact test of the two existing finite signed-flow conditions. A failed sufficient test alone cannot exclude transmission. The proofs below separate conditions on solutions from identities valid for every admissible record.

## S1 · Count force contributions even if their signs alternate

The [existing residual forces](LightDeflection/ReceiverDrive.lean) include the full on-site and neighbor terms after removing the uniform control oscillator. They are functions of χ and Ψ. Define

    Fₖ = |chiDriveₖ| + |psiDriveₖ|.

Let Sₖ be the previous [tailScore](LightDeflection/WakeScore.lean), the sum of magnitudes of the phase-weighted force sums from m through k−1, retaining both signs of each rotation. Sₘ = 0. One kick is the difference between two consecutive partial sums with a unit phase removed. The triangle inequality gives

    Fₖ ≤ Sₖ + Sₖ₊₁
    Σ Fₖ² + 2 S_N² ≤ 4 Σ Sₖ₊₁²,    m ≤ k < N.

[KickSample](LightDeflection/KickSample.lean) and [KickCount](LightDeflection/KickCount.lean) prove the inequalities including the final term. If at least c n updates have Fₖ ≥ b, then a Σ Sₖ₊₁² ≥ c b²/4. [KickSurvival](LightDeflection/KickSurvival.lean) applies [forceIff](LightDeflection/ForceSurvival.lean) to obtain survival of the actual later reading. A kick of either sign counts. No minimum on every update is required.

### Why one signed projection can miss a signal

The previous signed [ramp test](LightDeflection/RampTest.lean) remains sufficient. It can cancel when the observed field varies slowly. Let xₖ be the transverse χ component, α the populated χ rotation and yₖ = xₖ₊₂ − conj(α) xₖ₊₁. Let V include |yₘ|, |y_N| and the sum of |yₖ₊₁ − yₖ| from m to N−1. For the weighted signed projection R of the previous report, Lean proves

    |R|/n ≤ V/(0.36 n) + 76 (1/20)ⁿ.

[RampChannel](LightDeflection/RampChannel.lean) telescopes the projected forcing to the measured channel using [PulseMix.tracking](LightDeflection/PulseMix.lean). [RampCancel](LightDeflection/RampCancel.lean) uses [discrete summation by parts](LightDeflection/Oscillation.lean) and the first-contact bound. [RampFade](LightDeflection/RampFade.lean) shows that V/n → 0 implies |R|/n → 0. This does not assert V/n → 0 for this launch. The factor 0.36 comes from a proved lower bound on the imaginary part of α.

## S2 · Distinguish forward passage from local motion

At transverse χ component xₖ(z) form the centered time change dₖ and the weighted contrast rₖ on the incoming side.

    dₖ = xₖ₊₂(z) − xₖ(z)
    rₖ = 8 xₖ(z−1) + xₖ(z−2) − 9 xₖ(z)
    Pₖ = Re[dₖ conj(rₖ₊₁)]

The weights follow from the [depth reduction](LightDeflection/DepthUpdate.lean). [TravelLink](LightDeflection/TravelLink.lean) proves that the integrated direct flow is Σ Pₖ − (B_N − B₀). With ⟨u,v⟩ = Re[u conj(v)] the endpoint correction is

    Bₖ = 9 ⟨xₖ,xₖ₊₁⟩ + ⟨xₖ₊₁,rₖ⟩ + ⟨xₖ,rₖ₊₁⟩.

At either positive-depth receiver the first two transverse layers vanish, so B₀ = 0. Let O denote the [previous bypass and endpoint correction](LightDeflection/CutTrace.lean), the difference between total and direct cut sums. Both are positive exactly when

    Σ Pₖ > B_N + max(0,−O).

[TravelSign](LightDeflection/TravelSign.lean) rewrites this as a comparison of squared errors. For **any** q > 0 compare Σ|rₖ₊₁ − q dₖ|² + 2q [B_N + max(0,−O)] against Σ (|rₖ₊₁|² + q² |dₖ|²). The left side must be smaller. The combined theorem uses q = 1. This weight cancels from the sign test and has no role in the dynamics.

## T1 · Derive timing from the pulse remaining at each local tick

Each clock counts its own time from contact. Let uₘ(j) be the elapsed χ time during tick m+j, and let pₘ(j) be the fraction of the station's total intensity recorded strictly after sample m+j. The finite denominator is positive by the [reciprocal shot](LightDeflection/Reciprocal.lean). In particular 0 ≤ pₘ(j) ≤ 1, and pₘ(j) = 0 after the last recorded sample. Exact finite summation in [TailClock](LightDeflection/TailClock.lean) and [LagTicks](LightDeflection/LagTicks.lean) gives

    lagₘ = a Σ uₘ(j) pₘ(j),    0 ≤ j < N
    gₙ(j) = u₂ₙ(j) p₂ₙ(j) − uₙ(j) pₙ(j)
    lag₂ₙ − lagₙ = a Σ gₙ(j).

Each tick matters only to the part of the record still to come. This keeps distortion of the pulse and changes of the clock separate. [DelayError](LightDeflection/DelayError.lean) proves

    |gₙ(j)| ≤ |u₂ₙ(j) − uₙ(j)| p₂ₙ(j) + uₙ(j) |p₂ₙ(j) − pₙ(j)|.

Compare resolutions n and r by repeating each sample of the first r times and each sample of the second n times. No interpolation of fields or change to the update is involved. [TimeMesh](LightDeflection/TimeMesh.lean) bounds the absolute difference between their two lag differences by

    C(n,r) = (1/(nr)) Σ |gₙ(⌊k/r⌋) − gᵣ(⌊k/n⌋)|,    0 ≤ k < 76nr.

If C(n,r) becomes arbitrarily small for all sufficiently large n and r, the lag difference converges to a finite value δ by completeness of the reals. No limiting pulse shape, arrival speed or value of δ is supplied.

## T2 · Protect the order of the two observations

[TimeRule](LightDeflection/TimeRule.lean) bounds the amount by which the lag difference could shorten the travel time.

    Aₙ = a Σ max(0,−gₙ(j))
    Tₙ = G + lag₂ₙ − lagₙ ≥ G − Aₙ
    G = h χref/19 > 0,    h = 1/19.

G is the separation in scaled local-clock time of the two earliest possible arrivals. The χref here belongs to the populated control. It is distinct from the vacuum normalization 19. It suffices to prove Aₙ ≤ B eventually for a fixed B < G. T1 and T2 then imply G + δ ≥ G − B > 0. The [existing timing theorem](LightDeflection/TimedPassage.lean) gives the coordinate ratio √2/(G + δ). No equivalence with a physical radar calibration or a vacuum mode speed has been imposed.

## Quantitative bounds

[RecordBounds](LightDeflection/RecordBounds.lean) makes the two estimates explicit.

* Under S1, the later intensity sum divided by n eventually exceeds every threshold strictly below c b²/192. The factor 192 is 4 times 48. The first factor comes from the single-kick estimate. The second comes from the earlier comparison of accumulated forces with the actual receiver power. The first-contact and seed errors vanish under refinement. This bound depends on b and c. It supplies no numerical values for them.
* For any two resolutions satisfying Aₙ ≤ B and Aᵣ ≤ B with B < G, both travel times are at least G − B. Their coordinate speed estimates therefore obey |vₙ − vᵣ| ≤ √2 C(n,r)/(G − B)². This controls the change in the inferred speed without assuming one in advance.

## Remaining nonlinear estimates and checks against overclaiming

* S1 and S2 refer to different observables. A large Ψ reading by itself cannot prove positive directed χ transport. Positive cut signs alone cannot exclude a vanishing transported fraction. Identifying the retained reading with escaping radiation still needs a quantitative comparison if local storage or conversion dominates.
* The common-grid cost is stronger than convergence of a single scalar time average. The adverse sum can also be conservative because it discards favorable ticks. Neither condition is necessary. For instance, cancellation between oppositely signed g terms may stabilize the total despite a large absolute difference.
* The finite-time Maxwell and Metric results already used in the project establish the incident mode and timing algebra. They do not bound the local kicks, signed correlations or clock tails through 76n updates in the populated control. This calculation reuses the existing nonlinear drive, clock, C19 and phase lemmas. The four field estimates in the table have not been discharged by a sibling result.
* The control window, aperture, χ clock and both receiver positions are unchanged. There is no conclusion about K, L, their ratio or a need to change the governing equations.
