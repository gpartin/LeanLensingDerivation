# Can the point source fade into empty space?

**Yes.** The same v40.5 field equations admit a prepared point source for which the surrounding matter density fades to zero, the magnitude of χ approaches 19, and the change in the clock reading falls as 1/r. At zero source strength we recover the existing Maxwell plane wave in the illuminated region.

**There is a catch for lensing.** The clocks change at first order in source strength. For the launch below, the measured transverse carrier flow has zero first-order change throughout any finite detector window protected from the center and the edge of the illumination. The same conclusion holds after summing that flow over the window. A changed clock by itself therefore does not give us a first-order deflection in this measurement.

This is a separate boundary condition. The comparison specifies a populated reference for both matter and light. Its source calibration, velocity, clock units and open receiver tests stay separate. Neither branch has established an asymptotic deflection coefficient.

## 1. Change the preparation while keeping the equations

A lattice site carries two complex three-component fields, χ and Ψ. They follow the same two-layer update, with native step 1/19, the directed C19 area term, the χ spring and the sixth-power well. The 19-point stencil combines the center with six face and twelve edge neighbors. No bending rule is imposed.

In the original point family, turning down the source leaves a rotating background. [noFlatVacuum](LightDeflection/Passage.lean) rules out putting an empty flat region into that same fixed positive rotation. We instead set the common χ rotation rate to zero from the start. Ψ can still oscillate. This rate is distinct from the mass calibration K in the lensing comparison.

Let G be Gravity's existing C19 Green function. The normalized positive lattice Laplacian L satisfies L G = 1 at the origin and L G = 0 everywhere else. Let s ≥ 0 be the native source strength, R the χ magnitude, P the squared Ψ magnitude, and I the indicator of the origin. Take

    R = 19 − s G
    w(y) = 3 (y − 361)⁵ / 19⁸
    P = −w(R²) + 12 s I / R.

This is a constructed equilibrium with a prescribed Green profile. It does not show a compact object spontaneously making the entire profile from an initially empty lattice. The [radial balance](LightDeflection/EmptyProfile.lean) fixes P uniquely for this R within the aligned zero-rate family. Reflecting a site to a distant point of known positive sign proves G > 0 everywhere. The [admissibility and evolution proof](LightDeflection/EmptyBand.lean) gives a single right-hand neighborhood of zero strength that works at all sites and times. It applies the full C19 Euler equations in both fields.

## 2. Read the clock and the source energy

Off the central site the exact relation is

    P / 361 = 3 (1 − R² / 361)⁵.

For a nonzero weak source, residual matter remains at every finite distance. Its density falls like 1/r⁵ while the clock change falls like 1/r. Here r is the lattice radius used in Gravity's Green function. The [measured limits](LightDeflection/EmptyRead.lean) are

    P → 0,     R → 19,     clock = R / 19 → 1
    r (1 − clock) → s / (76 π).

The [two-layer energy calculation](LightDeflection/EmptyEnergy.lean) includes kinetic, on-site and neighboring contributions. At each fixed site, its right derivative with respect to s at zero is 228 at the origin and zero elsewhere. This is a statement about sitewise first variations. It does not exchange differentiation with a sum over infinitely many sites or measure the acceleration of a slow body.

## 3. What happens to the light?

There are two checks.

**Local propagation.** Write x = R²/361, z = P/361 and d = 1−x. The two local squared propagation factors from Metric satisfy (f−1)(f−x) = z f. At infinity the roots coincide. [EmptyRoots](LightDeflection/EmptyRoots.lean) factors the square root before differentiating on the physical side d ≥ 0. In the exterior z = 3d⁵. [EmptyOptics](LightDeflection/EmptyOptics.lean) proves that, at zero strength, the upper factor has right derivative zero and the lower one has right derivative −2 G/19. These are local factors. They do not determine how much of a traveling pulse goes into either mode.

**Direct evolution.** On two initial layers, the [launch](LightDeflection/EmptySeed.lean) keeps the point solution's Ψ. It uses the Maxwell carrier with the same transverse amplitude and phase as the control, and subtracts s G in the axial χ direction. This is a choice of incident data. The [finite patch](LightDeflection/EmptyPatch.lean) leaves the exact point solution outside the illuminated region. After initialization the fields evolve freely. At s = 0 the [Maxwell theorem](LightDeflection/EmptyProbe.lean) supplies the incident solution. For a sufficiently broad patch its interior agrees exactly with that solution for the specified time window.

Why can the light reading stay unchanged while clocks shift? Away from the center Ψ has size of order s^(5/2). Near the vacuum carrier the matter and area terms in the χ equation contain products of vanishing factors. The radial restoring force also has zero first derivative at χ density 361. The direct spring therefore carries the original transverse signal to first order. The [force proof](LightDeflection/EmptyForce.lean) checks this cancellation. At the center Ψ can be of order √s. To avoid assuming a smooth derivative there, the proof uses a smooth exterior extension and [exact locality](LightDeflection/EmptyLight.lean).

## 4. Exactly what the detector establishes

Choose any finite set D of detector sites, a final update N and the patch containing all sites within N+2 stencil steps of D. Require that no detector site can be reached from the origin in N+2 steps. In this window the source's long-range clock profile is present from the initial data. A fresh change at the center cannot yet reach the detector.

* [EmptyTransfer](LightDeflection/EmptyTransfer.lean) checks the transverse energy and individual signed bond transfers in the protected plane-wave region.
* [EmptyPatch](LightDeflection/EmptyPatch.lean) proves the finite illumination result for every bond.
* [EmptyWindow](LightDeflection/EmptyWindow.lean) proves a zero first source derivative for the signed carrier flow summed over D, neighboring directions and all updates through N, with any fixed source-independent weights. This includes fixed directional projections.

The control signal itself can be nonzero. Zero response means the part proportional to source strength is absent in this measurement. This proof excludes neither higher-order changes nor a contribution after the center or an illumination edge can influence the record. It does not cover the whole flyby, a source-dependent choice of detector times or a general electromagnetic energy measurement.

## Consequence for Einstein's coefficient

The response after signals from the central site arrive remains open.

## Reuse and verification

The proof starts from [C19Core](https://github.com/gpartin/C19Core/blob/256162ba4119650411258c4776638458ad21a481/C19Core/Compatibility/Infinite.lean) at 256162ba, [Gravity](https://github.com/gpartin/LeanGravityDerivation/blob/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d/LeanGravityDerivation/Stage2.lean) at dc0c63d3, [Maxwell](https://github.com/gpartin/LeanMaxwellDerivation/blob/8ba1c40fa36fa88d01a8c658680f2f33d920c64f/LeanMaxwellDerivation/Radiation.lean) at 8ba1c40f and Metric at baecb6ed. The full pins are in the [manifest](lake-manifest.json). Within lensing it reuses [reflection order](LightDeflection/GreenOrder.lean), [vacuum response](LightDeflection/VacuumResponse.lean), [locality](LightDeflection/Crossing.lean), [regularity](LightDeflection/Variation.lean), [carrier energy](LightDeflection/CarrierEnergy.lean) and the [finite buffer](LightDeflection/BodyCalibration.lean). No simulation or fitted gravitational parameter enters these proofs.
