# Does charge plus initial motion force a positive gravitational calibration?

**No. The same positive charge can accompany an arbitrarily small response over any specified finite window, even when the body starts moving.** This rules out a uniform estimate based on those two facts. It does not settle the coefficient for a fixed freely translating body.

## The exact preparation

Use the two-site [Passage record](LightDeflection/PassageRules.lean) on the populated point background. Fix the inner site j, the positive drive v, the number m of updates to wait, the length N > 0 of the observation and the mesh n. The amplitude a controls the transverse χ component of the earlier layer. With the same source parameter s and the same matched control, [PushMotion](LightDeflection/PushMotion.lean) gives the excess charge near zero source

    Q(s) = 19 [dose(outward j,s) + dose(j,s)].

It does not depend on a. The initial control speed in the inward chart after the first push is 4 a² S v / (19·361), with S > 0. So every positive a gives positive initial speed, but the speed is not held fixed as a changes.

## Why the result includes later nonlinear interactions

[Mobility](LightDeflection/Mobility.lean) lifts [Variation](LightDeflection/Variation.lean) to joint twice continuous differentiability in (a,s) near (0,0) at every finite update. At a = 0 the two layers are axial. Matter.axialForever keeps them axial at every site, even with the directed push. Hence W = χ ∧ Ψ vanishes. Each current contains the product of W at both ends of a bond. Its first derivative in a also vanishes there because each differentiated product still contains one zero factor.

For each fixed finite record the mixed derivative theorem of Mathlib permits taking the source derivative first. The normalized weak current and its amplitude derivative at zero are therefore zero at both endpoints. Passage.window then gives the same result for the entire mean acceleration, with no choice of a launch cutoff. The exact center step also gives

    baseline(0) = lateral(j) + 1,
    baseline′(0) = 0

where the argument is the transverse amplitude. With the actual changing baseline included, the converted response M(a) obeys

    M(0) = M′(0) = 0.

Thus M(a)/a tends to zero at every fixed finite window. No uniform rate as the number of updates grows has been derived.

## Test with the same light

Given any aligned finite optical record, matchedSmall preserves the shot, all optical rates and positive charge, recomputes the measured radius and returns a nonzero moving launch with |M| below any positive tolerance ε. Its baseline is within ε of the axial value. For the converted optical reading L and any candidate c, alternatives gives

    |L − c M| ≥ |L| − |c| ε.

The theorem varying carries this through a sequence of specified records with ε tending to zero. The resulting M tends to zero. If the light reading tends to L∞, the residual tends to L∞ for every finite c, including four. If L∞ is zero this still supplies no positive denominator.

## What this excludes

This proves that initial motion, nonzero charge and finite alignment alone cannot force a positive calibration uniformly across these launches. The construction chooses a after the mesh and window. It does not show that a particular fixed nonzero a loses the signal, that the two-site excitation remains a localized translating body, or that the escaping optical reading is a physical direction. In particular it cannot exchange the amplitude and refinement limits. The coefficient remains open. A decisive comparison needs evolution estimates on the same fixed physical preparation through refinement.

## Reuse and checks

Continues [transport](TRANSPORT_BOUND.md) and [push balance](PUSH_BALANCE.md) on local 330cf96f23d1d8394564776c45533498a5e6c3d8 plus working tree. Reused axialForever, gravityAxial, flowArea, bodyVelocity, chargePair, freeSpeed, mobile, recordData, window, radius and alignSample. Local and refreshed public discovery reviewed for this comparison. No simulation, changed dynamics or fitted scale. The incremental owner audit passed for 571 modules including 36 new theorems. All 15 dependency pins passed separately.
