# Which mode is connected to Maxwell light?

20 December 2026 · Paper 45 v40.5 · V3.7 action · [Lean proof](LightDeflection/BranchID.lean)

**At the launch pitch π/3, the faster mode connects continuously to the vacuum Maxwell wave on the uniform path below.** The slower mode ends in a pure Ψ perturbation. We can calculate two different finite detector responses from the same run. Neither limiting deflection coefficient has been established.

## Identify the signal before testing gravity

Each lattice site carries χ and Ψ. The two modes are different ways the transverse components of these fields oscillate together. No additional field is assigned to a site. I use the reference diagonal launch and vary the squared amplitudes of spatially uniform backgrounds with a parameter q from zero to one.

    r²(q) = 361 + q (r₀² − 361)        p²(q) = q p₀²
    r₀ = 15.130466                     p₀ = √bath

This is a choice of continuation in the space of uniform states. The parameter is neither time nor gravitational strength. It does not describe a crossing into the populated region. The two clocks follow the original field loads at each q.

For each positive rotating frequency y below π, the two rows of the existing [dispersion equation](MODE_INDEX.md) have diagonal entries u and v and common off-diagonal entry j. At pitch π/3 the spatial factor is 22 and the step is 1/19. The determinant is uv − j². Its signs at zero, π/2 and π are respectively positive, negative and positive. The quadratic form divided by 1 − cos y increases strictly for each nonzero test vector. Together with the diagonal signs this gives exactly one root on each side of π/2. Continuity and uniqueness prevent the labels from swapping.

| Result | Lower rotating frequency | Higher rotating frequency |
| --- | --- | --- |
| Continuous vector in (χ, Ψ) order | (−v, j) | (j, −u) |
| Vacuum at q = 0 | Transverse χ, cos y = 350/361, the Maxwell phase | Pure Ψ at a different frequency |
| Populated at q = 1 | Faster, over twice the other group speed | Slower, positive group speed |
| Local phase at fixed frequency nearer the source | Advances faster | Advances slower |
| Deflection of escaping energy | Open | Open |

See `lowOnly`, `highOnly`, `tracks`, `vectors`, `vectorTracks`, `vacuum`, `populated` and `comparison`. The frequency match uses [vacPhase](LightDeflection/LaunchTransfer.lean) and Maxwell's Wave.phase_exact. These statements concern the two selected forward roots at one spatial pitch.

## How much signal does each carry?

In the homogeneous linear comparison, take the two forward components excited by the launch. At every step and for each forward depth jump of one or two, the faster component's isolated χ current exceeds 36 times the slower component's positive current. The combined current is also positive (`transport`, using [forwardControl](LightDeflection/ForwardControl.lean)). Interference means these two isolated numbers cannot be converted into percentages of the whole pulse.

The existing [receiver result](LightDeflection/ForwardControl.lean) also detects both filters at the first advancing sites for sufficiently weak sources. The lower-frequency amplitude there exceeds 160 times the other amplitude. This is a first reading, in amplitude units. It gives no late-time energy fraction.

## Separate deflection measurements

Apply [the two-layer readout](LightDeflection/ModeReadout.lean) to both fields at each sampled site, restore χ's reference rotation and accumulate the directed link current. At the reference pitch each filter returns its own pure forward wave and kills the other (`selective`). The actual two-site pulse has a range of pitches. The filters can respond to other parts of it as well. Their sum need not reproduce the total current.

For each filter y and each of four planes, let E be the accumulated directed current and M the same sum weighted by lateral offset. A prime means the derivative at zero source strength. The theorem `waveRate` applies [the native χ and Ψ variations](LightDeflection/PulseInteractions.lean) at both layers. Theorems `integralRate` and `angleRate` then give

    Hᵧ(t) = (M′ E − M E′)/E²
    Xᵧ = B [(Hᵧ(c) − Hᵧ(a))/sep(a,c) − (Hᵧ(e) − Hᵧ(d))/sep(d,e)]

H is the change of the measured center on plane t. The ordered planes a,c are upstream and d,e downstream. B is the impact label. Positive X corresponds to inward turning under this convention. Retaining E′ accounts for changes of throughput. The four-plane measurement requires positive control current on every plane for the channel used.

For a matched sample use the separate matter probe from [Passage](LightDeflection/PassageRules.lean). Write A for its weighted impulse divided by its observation count. With the same launch, alignment, smooth matter response and positive finite material calibration, `reduction` and `both` give

    C_low  = 4 X_low  / A
    C_high = 4 X_high / A

The 4 comes from converting the sample's matter scale to its optical units. The finite reading equals four exactly when Xᵧ = A (`fourTest`). This does not require equality at every finite distance to recover four in the limit. If A approaches a strictly positive finite value, Xᵧ − A must tend to zero. A common reference scale here compares the filters on one sample. It does not calibrate two different physical signal speeds.

## What remains undecided

The [local phase result](MODE_INDEX.md) alone would favor inward refraction for the slower mode. The faster Maxwell-connected mode has the reverse ordering. The omitted relative Ψ rotation has the same first-order spatial Green difference. The local calculation therefore cannot establish even the sign of the exit angle.

The outstanding physical test is to justify the escaping signal and its measured scale, then compare its weighted full-passage turn against the independently positive matter response in the physical limits. Newton's free-fall calibration is still open in the reviewed snapshot. A second branch matching four would not change the vacuum polarization of either one.

## Reuse and validation

Local working tree based on LeanLensingDerivation 284352eb7b57443b422104886e9e9c8839aa8028. Discovery covered 24 local checkouts and a refreshed 21-repository public snapshot. Reused LeanMetric baecb6ed73140d018e817291b609d29e85c48594, LeanGravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, LeanMaxwell 8ba1c40fa36fa88d01a8c658680f2f33d920c64f and C19Core 256162ba4119650411258c4776638458ad21a481. Newton snapshot 67c9bc4b4597ee916459d38b4c2ce861e90a985e was consulted separately.

No simulation or new dependency. The repository audit covered 609 modules and all 30 new theorems. The dependency checks passed.
