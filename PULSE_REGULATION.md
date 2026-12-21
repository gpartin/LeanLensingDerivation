# How much of the early inward light response survives local regulation?

[Lean proof](LightDeflection/PulseRegulation.lean) · [Previous layer calculation](PULSE_SLICE.md)

**The direct change in Ψ strength works against the earlier inward signal. Even with that effect included, the terms evaluated so far give a strictly inward contribution at both early detector planes.** The full comparison still contains neighbor and field interactions. Two inward shifts can give an outward slope if the nearer shift is larger after normalization.

This calculation uses the same populated two-site Maxwell launch, Paper 45 v40.5 equations, V3.7 action, complex χ and Ψ and centered step 1/19. The two input layers are numbered 0 and 1. Three updates produce layers 2, 3 and 4. The quantities below are weak-source derivatives at zero strength. The sign result uses positive lateral offset and launch depth D with D + 6 < 0, so both detectors are upstream. Depth is a lattice label. A physical distance or angle still needs the χ-regulated measurement.

## What changes at a single site

At depth D + 3, let z denote the transverse χ component at layer 3 in the control. Write y for half the difference between its source derivatives at the site and its mirror. The earlier signed moment O sums the real projections Re(z conjugate(y)) weighted by each site's lateral displacement. O is negative in the inward convention.

[CoreSplit](LightDeflection/CoreSplit.lean) and the 19-point stencil give the exact coefficient multiplying the current transverse field at a site. Here ρ denotes squared vector norm and w is the χ restoring term.

    A = 2 − (48 + ρΨ + w(ρχ)) / 361
    w(u) = 3 (u − 361)⁵ / 19⁸
    1.706 ≤ A ≤ 1.8   in the control

The 48 comes from twice the total bond weight of 24. The bound includes the transverse fields. Let h be half the difference of the axial Ψ population derivatives between the two sites. The mirror-odd update and its paired local contribution are

    y₄ = A y − h z / 361 + change
    localTerm = A² Re(z conjugate(y)) − A h |z|² / 361.

The first term carries the earlier signal. The second opposes it after lateral weighting. The proof retains the neighbor sum, phase-sensitive area force and changes of transverse Ψ and the χ well in `rest`. The derivative of its mirror difference gives `change`. The interaction also includes the control bond field paired with the full y₄. The identity `balance` restores all of these terms.

## Why the cancellation is bounded

Let i⁻ be one long diagonal step back from site i and f = 1 + bath / 361, with bath the control background Ψ population. The two orders of a long and a short step give the exact identity `priorExact`

    4 f · 361 · Re(z conjugate(y)) = |z|² (2 h(i) + h(i⁻)).

The two source differences are linked. [GreenOrder](LightDeflection/GreenOrder.lean) gives a positive difference G of the source kernel on the inner side of the mirror. Only one edge can cross the mirror without landing on it. Its value is −G at the center, so the sum of positive neighboring values, with weights, is at most 25 G. Apply that inequality at i⁻ and keep the direct path to i plus three two-step paths. Their products of weights are 4, 1 and 1. This gives

    G(i⁻) ≥ (1/25 + (4 + 1 + 1)/25²) G(i) = (31/625) G(i).

Off the source, h is a fixed positive multiple of G. Reflection supplies the corresponding inequality on the other side. No division by a possibly zero wave amplitude is needed. Summing the resulting local terms gives a signed contribution U satisfying

    (81/25) O ≤ U ≤ −0.998 O.

Since O < 0, U could still point either way. Its outward part is bounded above by 99.8% of |O|.

## What the detectors establish

With M the earlier coupled interior moment, [PulseSlice](LightDeflection/PulseSlice.lean) already bounded M/O. Adding U to the earlier partial near reading gives the following strict signs in the doubled numerator convention.

    N = (727/722) O + (343/361) M + U < 0.0108 O < 0
    F = (18/361) M < 0

Thus the partial near magnitude exceeds 1.08% of |O|. This percentage compares signed moments. It does not measure transmitted energy or the deflection coefficient.

Let R be the near forward reading divided by the far forward reading in the control. The exact test for the full three-update slope is

    inward  ⇔  remainder > R F − N.

The remainder combines the D + 3 interaction, the D + 4 force response, the mixed area term and the D + 5 loss term with their actual signs and normalizations. If R ≤ 31, an inward slope requires a strictly positive remainder. The earlier threshold in PulseSlice grouped the local terms differently. Neither threshold determines R.

The unresolved optical task is to control that remainder and the normalized direction through the whole passage. This finite record does not establish sustained inward bending. The independent matter calibration remains with the Newton work. Einstein's coefficient of four is still undecided. No simulations were used.
