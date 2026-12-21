# Two shortcuts to the weak deflection coefficient

The timing calculation reduces the calibration work. The exact vacuum Maxwell solution cannot simply replace the populated point history. Neither argument determines the deflection coefficient.

## 1. Use the time taken by light as the unit of distance

Compare two experiments for the same source family. Measure the inward acceleration of a slow body at radius r and the change in the angle of light passing at distance b. A and T denote the respective derivatives with respect to source strength at zero after subtracting the control. Use the same source convention and wave units in both. R(r) denotes half the round-trip time of the reference signal over the source-free baseline r. A site address alone does not measure distance.

[EchoAudit](LightDeflection/EchoAudit.lean), theorem `timedComparison`, proves the following implication along sequences of distant measurements. Here c is the positive far signal speed and K is positive.

```
R(r)/r → 1/c       r² A(r)/c² → K       b T(b) → L
                 ⇒ b T(b) / [A(r) R(r)²] → L/K
```

At equal baselines b = r, compare the angle response with A(r) R(r)²/r. The denominator is acceleration times the square of the one-way light time, divided by the radius. No factor of one half enters this normalization. The numerical speed drops out. Even an unbounded timing offset is admissible if it grows more slowly than the baseline. The hypotheses still include both physical limits. In particular, observing a ratio would not by itself establish their existence.

**What could go wrong?** Using speed v for ranging when the calibration requires c multiplies the answer by (v/c)² (`speedBias`). A common rescaling cancels with vanishing errors in the scaled lengths (`commonLimits`). This gives a reason to test the actual signal protocol before using the cancellation.

**Does the source change the ruler?** For three equally spaced readings, take a measured coordinate x/c + σ d(σ,x), with source strength σ. Assume the three positions depend differentiably on σ and the delay is continuous along each reading at zero. If the control coasts and the common duration varies differentiably, its derivative multiplies a zero control acceleration. The residual in the weak response is the second difference of the static delay g(x) = d(0,x) divided by the squared duration. See `echoSlope`, `echoAcceleration` and `echoNative`.

```
[g(r + u h) − 2g(r) + g(r − u h)] / h²
```

This vanishes at rest and tends to zero for speed u approaching zero at fixed r and fixed nonzero sample duration h when g is continuous there (`slowDelay`). At finite speed, g(x) = x² gives exactly 2u² (`residualExample`). Time-dependent delays, unequal sample durations and uniform control through changing measurement windows require separate justification.

## 2. Use the vacuum Maxwell proof on the gravity background

The [prior audit](WAVE_STANDARD.md) traces the preparations to C19Core, C19FieldSectors, Gravity and Metric. The exact gravity history already has matter present at zero source strength. Turning off the source and removing matter are different interventions.

[VacuumAudit](LightDeflection/VacuumAudit.lean) reuses the axial history and the centered update. Keep two consecutive χ layers of that history and remove Ψ at one site on the second layer. At that site the next layer changes by

```
χ_next(replacement) − χ_next(original) = h² |Ψ|² χ,     h = 1/19.
```

The term is nonzero in the axial component for sufficiently weak sources, including zero (`removal`, `noVacuumReplacement`). Changing neighboring Ψ values cannot fix that update. The substitution fails before measuring any light deflection. This calculation does not exclude a transverse wave traveling through a populated region.

[VacuumResponse](LightDeflection/VacuumResponse.lean) also checks the separate experiment of keeping Ψ zero everywhere. Assume free evolution, the exact prepared Maxwell history at zero source, differentiable χ density and zero first-order change in transverse component 0 on the first two layers. The baseline has |χ|² = 361. The radial coefficient −3(|χ|² − 361)⁵/19⁸ has zero first derivative there. The remaining linear neighbor term propagates the zero transverse variation (`flatVacuum`, `quietBonds`, `quietTransverse`).

Using the existing carrier force split and squared-amplitude derivative, `quietEnergy` and `vacuumMoment` give zero first derivative for transverse carrier energy and any fixed finite weighted sum of it at every fixed layer. This result concerns a restricted vacuum family. It does not control a moving detector, a changed incoming transverse wave, a driven boundary, a populated lens or an exchange of weak and infinite-time limits.

## What remains at the first open step

The [existing long-wave bounds](WAVE_STANDARD.md) constrain isolated transverse modes. The pulse question remains open. In the joint comparison the benchmark is L = 4K with an independent positive K.

All calculations use the native v40.5 equations or conditional statements about wave measurements. No simulation, imposed ray law or fitted coefficient enters.
