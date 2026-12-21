# Can later arrivals still change the measured turn?

[Lean](Checks/ReturnBound.lean) · [Reciprocal calibration](RADAR_MATCH.md) · [Target](Checks/FlightAudit.lean#L59)

**Open.** The actual two-site flight rules out exact retracing of the full control field. It also guarantees positive carrier energy beyond every receiver at late times. Neither result proves a final angle. We obtained a tighter bound on how far later crossings can move the measured turn. The two field estimates needed to use it for arbitrarily late records remain unproved.

## What the actual launch establishes

[noRetrace](Checks/ReturnBound.lean#L417) uses the same control history as the [radar proof](Checks/RadarMatch.lean#L36). In any extension of K > 0 updates after N, the site at the advancing front on layer N+K+1 has a nonzero transverse χ sample there. The causal support theorem gives zero at that very site on layer N. Hence the entire recorded field cannot equal its time reverse, even on just the K+2 relevant layers. Ordinary reflection does not require retracing the whole field. Local returns can still cancel, and the first signal's amplitude can be tiny.

[allFour](Checks/ReturnBound.lean#L445) applies to every aligned planar launch with the emitter upstream of the first receiver. For every refinement index k ≥ 1 and every recording time T ≥ (L + e) firstGap, carrier energy is strictly positive beyond each of the four planes. L is the original number of diagonal intervals upstream and e is the last plane label. This sufficient time follows from the existing clock cut and front travel, without fitting a speed. It does not give a positive lower bound uniform in k.

The same theorem gives the signed energy identity

    energy present beyond the plane = signed crossing + net local supply.

Therefore the signal beyond a receiver can be positive while its signed crossing is zero or negative. The observer tracks the transverse χ component 0. The other fields can transfer energy into it. The ratio used by the receiver is valid only with a positive crossing.

## Test of the previous bound

The [two-cut identity](Checks/ReturnBound.lean#L187) keeps the old center and the updated energy of each plane. It first combines the four signed weights on each link. No monotone growth of received energy is assumed.

Let u be the control carrier over the added window. Let v be the derivative that changes sign across the beam, weighted by the four receivers and corrected for their changing denominators. Let R reverse all K+2 layers. The transfer F of these two fields is bilinear and reverses sign under simultaneous reversal. Lean verifies

    4 F(u,v) = F(u + Ru, v − Rv) + F(u − Ru, v + Rv).

[hiddenCost and necessary](Checks/ReturnBound.lean#L497) show why the old product bound can be too strong. If its late-time smallness test holds, then in every sufficiently late fixed window the sum of the absolute net control transfers on all retained links must tend to zero under refinement. Each link is summed in time before taking the absolute value. This extra demand concerns transmitted energy itself, even when the corrected directional response vanishes. We have neither proved nor disproved that demand for the full flight.

## What the tighter proof needs

For each retained link, let E(x) and O(x) be the nonnegative squared diagonal costs of x + Rx and x − Rx. [tightTurn](Checks/ReturnBound.lean#L623) proves for readable endpoints

    4 |turn(N+K) − turn(N)| ≤ Σ [√(E(u) O(v)) + √(O(u) E(v))].

[improved](Checks/ReturnBound.lean#L597) proves that the square of this bound never exceeds the old product. A zero corrected response costs zero even with a large control signal. The factor 4 here is from the algebra of reversing a sequence. It has no bearing on Einstein's coefficient.

[sufficient](Checks/ReturnBound.lean#L661) reaches the exact proposition FlightAudit.LateControl **conditional on** two estimates on the evolution.

1. At all sufficiently late fixed times, after enough refinement, the net local supply stays below the carrier energy present beyond each plane. This is precisely positivity of the signed readings under the balance above.
2. The tighter mixed sum, multiplied by the reference impact divided by μ and mesh spacing, becomes arbitrarily small for all sufficiently late pairs of fixed times after refinement. This is a sufficient condition. The triangle inequality may still lose cancellation across links.

Neither estimate is supplied by the mere existence of the advancing front, by local force cancellation, or by reciprocal clock calibration. The fixed-waveform [obstruction](REFINED_FLIGHT.md) stands. No result here identifies the asymptotic Maxwell direction, proves inward bending, or decides the coefficient.

## Verification

Local lensing working tree on 284352eb. Existing dependencies unchanged. Cached public discovery and local sources only. After the [standalone prerequisite checks](RADAR_MATCH.md), compile RadarMatch to an object and check the new file separately from the project audit.

```powershell
lake --old env lean -o .lake/build/lib/lean/Checks/RadarMatch.olean Checks/RadarMatch.lean
lake --old env lean Checks/ReturnBound.lean
python -B -X utf8 verify.py --old
```
