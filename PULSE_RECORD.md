# What the receivers record one update after first arrival

[PulseRecord.lean](LightDeflection/PulseRecord.lean) gives the calculation under the Paper 45 v40.5 equations and V3.7 action. The [previous calculation](PULSE_WAKE.md) removed the end terms to isolate an interior contribution. This calculation restores them and uses the actual full-plane carrier reading.

**The forward reading grows at both early detectors.** For the two-site Maxwell launch into the populated background, the readings at depths D + 5 and D + 6 are strictly positive after two updates. Both are strictly larger after three updates. The inequalities persist for sufficiently small changes of the source strength. D labels the depth of the launch tip. Each site stores complex χ and Ψ, and the receiver reads the transverse χ carrier. Grid depths are labels. The internal clock and ruler still depend on χ.

## Why the forward signal survives this update

At the first update after arrival group every crossing into a given site. Let b be the previous transverse field at a neighbor, c its new value, and w the new value at the receiving site. The receiving site was previously dark. Let S be the weighted sum of the b values times 2/361, the χ spring contribution. Let W be the sum of crossing weights, at most 24. The real dot product of two complex values uses the conjugate of the second.

    4 × increase = Σ weight × |c|² + 361 × dot(S,w) − W × |w|².

This is the exact change in recorded forward transfer at that site, including stored energy. The extra sites added by the larger screen have zero earlier transfer. The [area estimate](LightDeflection/PulseWake.lean) gives |S − w| ≤ |S| for the third update. Squaring gives 2 dot(S,w) ≥ |w|², so the increase is at least

    (Σ weight × |c|²) / 4 + (313/8) × |w|².

The [nonzero leading site](LightDeflection/TipDominance.lean) makes the plane sum strictly positive. The coefficient 313/8 is a bound in this field normalization. It is unrelated to the gravitational deflection coefficient.

The same comparison works at every outer arrival plane D + 2m + 2 with m ≥ 1 for the zero-source control. At that plane a nonzero new field can only occur at the [unique foremost site](LightDeflection/FirstPlane.lean). The [single predecessor bound](LightDeflection/TipChain.lean) controls its area correction. The complete reading at update m + 1 strictly exceeds the positive reading at update m. The plane moves with m. This does not give a distance-independent signal floor, growth at all later times at a fixed detector, or a measured propagation speed.

## What decides the sideways direction

The two forward readings are the denominators of the observer's two lateral centers. With positive lateral offset and D + 6 < 0 the retained interior alone slopes outward at update three. The complete signed response includes the final fields as follows.

* At D + 6, the earlier field can contribute to the mixed term only on the axis. Its lateral weight is zero. The receiving site's own final power cancels by reflection. Only the new neighbor powers remain in the signed numerator. This cancellation holds at every outer arrival plane for any source strength.
* At D + 5, the time sum plus both endpoint terms gives half the sum of three contributions. The first two are the earlier mirror contrast and the [inward interior transfer](LightDeflection/PulsePhase.lean). Together they give a strictly negative number K₃. The third, J, uses only the new layer's weak response paired with control fields. The factor one half applies to all three.
* Let H be the outer plane's weighted final mirror contrast before halving. Write F and G for the full inner and outer forward readings at zero source. Then the only remaining combination of new weak responses is U = J − H F/G. Both readings use the same launch, source and recording duration.

The exact derivative of the two-plane direction is

    −(K₃ + U) / (2 F × plane separation).

Here K₃ denotes the earlier optical terms only. It is independent of the symbol K used for the matter calibration. For an inward slope the new contribution U must exceed −K₃. Lean proves the equivalence and a strictly positive lower bound on that threshold in `turnTest` and `required`. The value of U is still open. A comparison of incoming and outgoing directions over the entire pulse would require later layers and both forward normalizations. No simulation, geodesic assumption or fitted coefficient was used.
