# What survives after the first update?

The initial inward movement and the first light arrival cannot by themselves supply the gravitational comparison. The [Lean proofs](LightDeflection/PassageRules.lean) give the discrete rules below on the populated background. They retain the nonlinear evolution, the signed flux of returning light and the full charge normalization.

[First release](RELEASE_SCALE.md) · [Seven direction pairs](JOINT_CHANNELS.md)

## Matter over any window

Keep the same history of the two adjacent sites, including their surrounding fields. The preparation may include a push. Theorems `initialRegular`, `allRegular` and `recordData` prove that every finite layer varies differentiably with source strength s at zero. This removes the need to assume differentiability separately at later times for this preparation.

Let Q be total excess charge. For each update k, sum the signed area current on the full region the disturbance can reach. Weight each link by its C19 weight and change in inward coordinate. Call this sum Jₖ. Define

    Uₖ = ∂ₛ [19 Jₖ / Q] at zero
    kickₖ = Uₖ₊₁ − Uₖ
    mean response from m for N updates = (U(m+N) − U(m)) / N.

The factor 19 converts the current difference to acceleration in the native step. The control is subtracted through the derivative. The charge inside the derivative may change with s. A kick is the actual weak-source derivative of the charge-center acceleration (`kickLaw`). The intermediate currents cancel (`sumKicks`, `window`). The endpoints include all directions, even those absent at release.

For the initially resting pair, `afterFirst` splits off exactly one initial kick. With the lag and radial scaling of the earlier release calculation, its integrated contribution to a growing time average tends to zero (`firstFades`). More generally, if the sum of kicks **after weighting by squared radius and clock conversion** stays bounded while the count grows, the limiting calibration is zero (`boundedImpulse`). Whether that sum actually stays bounded is open. Positive calibration requires sustained growth of this weighted sum.

## Light crossing each plane

At each update k, Pₖ is signed energy crossing the plane in the source-free control. Yₖ is the derivative of the signed sideways energy moment at zero source. Sum the full plane, including links outside earlier windows. Finite propagation makes the newly added sites contribute zero to earlier updates (`netStep`). At a positive total control crossing the measured weak center is

    Z(N) = Σ Yₖ / Σ Pₖ      for 0 ≤ k < N.

For the two-site tandem launch, the energy moment is zero on and ahead of the outermost plane permitted by the stencil (`edgeMoment`, `edgeKick`). This says nothing about whether that plane carries detectable energy. It leaves the later turn open.

If z was the reading after m updates, the change after another k updates is the sum of Y − zP during those later updates, divided by the new total signed energy (`lateShiftLaw`). This includes energy that returns across the detector. Given a positive limiting total, convergence to any proposed z is equivalent to the accumulated correction tending to zero (`limitReading`). No infinite transmission or stable direction has been assumed as a result.

## Shared units and the coefficient

Take the change of Z across each pair of planes divided by their separation. B is the incoming slope minus the outgoing slope, multiplied by the impact label. R is the control matter radius in labels, T the measured reciprocal lag and ρ the reference clock rate. Define

    A = R² (T/ρ)² Σ kickₖ / N
    K_record = A / (4√2)
    L_record − c K_record = [B − (c/4) A] / √2.

With the existing source convention γ = 1/(√2 d), the length d per lateral label cancels exactly. The measured lag remains. Theorem `fullRule` connects this expression to the complete signed calculation. Theorems `calibration` and `coefficient` compose the discrete rules with the existing ratio theorem for a common family of records.

At four, the remaining test is **A approaches a positive finite value and B − A approaches zero**. Neither follows from the prefactor 4 in the conversion. The missing estimates must follow the moving localized body and uniquely escaping light in the order of limits, with a justified source map, timing and observer corrections. The finite identities alone cannot establish those physical properties.

## Reuse and checks

This continues V405-LENSING-RELEASE-SCALE-20261219 and V405-LENSING-JOINT-CHANNELS-20261219 on local 330cf96f23d1d8394564776c45533498a5e6c3d8 plus the working tree, using the same [pins](lake-manifest.json). The public and local discovery review found that the Lorentz axial vacuum energy law, Gauge's empty-matter agreement and the DarkMatter compact comparison use different preparations. The prescribed exit waveform does not give the populated scattering limit. The calculation reuses nextSmooth, areaSmooth, bodyVelocity, chargePair, matchMean, offFlow, smoothFlow, narrow, planeEq, reducedMass, scaleLimit, nativeCombined and ratioLimit.

Incremental audit passed for 568 modules with 28 new theorems. The 15 dependency pins passed separately. No simulations, fitted coefficient.
