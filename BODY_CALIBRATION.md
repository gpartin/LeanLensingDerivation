# Stage 15B · What keeps moving after release?

**The matched weak probe keeps the 34.29% response for each protected finite observation. The acceleration of a bound nonlinear electron remains undetermined.** The two tests measure different things. In the first we count charge entering a region around the source. In the second we follow the location of a localized excess of charge, including any charge that separates from the core.

This is a local extension of [Stage 15](MASS_CALIBRATION.md) under the same Paper 45 v40.5 / V3.7 framework lock. No simulation, geodesic equation, gravitational force or target bending angle enters the proof.

## 1. Reuse and the change of exterior

The earlier Metric bound-state work found a constrained stationary transverse profile on a finite reciprocal lattice. It uses a longitudinal regulator χ, transverse Ψ and no axial matter bath. Its traveling construction uses periodic boundaries. The isolated moving state and its identification with a nonlinear electron were left open. The Dirac calculation describes a mode in a different preparation. None of these results supplies a mobile, stable nonlinear electron in the present bath.

Here the Gravity history has nonzero axial matter everywhere for sufficiently weak sources, and its far regulator magnitude is R = 15.130466. The empty exterior with χ approaching 19 is a different boundary condition. We use the same point history as the optical experiment. The inputs include the earlier Metric rotor identities, Gauge matter charge, Gravity kernel, [native update](LightDeflection/Native.lean), [finite propagation](LightDeflection/Packet.lean), [bond reversal](LightDeflection/FlightBalance.lean) and [Stage 15 continuity](LightDeflection/MassContinuity.lean).

## 2. Exact nonlinear motion in the discrete system

Let h = 1/19 be the update interval, L the unnormalized C19 sum of weighted center-minus-neighbor differences, and W = χ ∧ Ψ in the repository's component order. For a history q, the charge and directed current per unit bond weight are

    ρₙ(i) = Im Σₖ [conj(Ψₙ,ₖ(i)) Ψₙ₊₁,ₖ(i)] / h
    Jₙ(i,j) = −Im Σₖ [conj(Wₙ,ₖ(i)) Wₙ,ₖ(j)] / 361.

Subtract the charge of an axial reference history r. Its current vanishes. Outside a finite patch A the first two layers must coincide with r. At any finite tick only finitely many sites can differ, even if the two histories share a long χ tail. Let Q be total excess charge, with Q ≠ 0. In any fixed readout u(i), form

    Xₙ = Σᵢ u(i) [ρₙ(q,i) − ρₙ(r,i)] / Q
    Bₙ = Σᵢ Σⱼ wᵢⱼ [u(j) − u(i)] Jₙ(i,j).

The inner sum runs over the 18 neighbors. Both orientations are included. Choose one aperture large enough for the full causal support through n+2. The local continuity law and bond reversal give

    Qₙ = Q₀
    Xₙ₊₁ − Xₙ = h Bₙ₊₁ / Q
    aₙ = (Xₙ₊₂ − 2Xₙ₊₁ + Xₙ) / h² = (Bₙ₊₂ − Bₙ₊₁) / (h Q).

This is the signed charge center. Positive and negative excesses can coexist. Radiation still counts. See [bodyConserved](LightDeflection/BodyCharge.lean) and [bodyAcceleration](LightDeflection/BodyMotion.lean).

### Source versus control

[BodyCore](LightDeflection/BodyCore.lean) constructs a compact transverse profile v(i) on the actual rotating history. Multiply axial χ on its two input layers by arbitrary real profiles f and g. Add transverse Ψ values conj(zᵢ)vᵢ and vᵢ. The phase data zᵢ can vary by site. The axial comparison evolves with the same initial χ multipliers. The full nonlinear equations evolve both fields freely from then on. The common charge is Q = Σᵢ Im(zᵢ)vᵢ²/h, positive for a nonzero profile with strictly positive phase sines on its support.

Repeat with the source removed, holding f, g, v and z fixed. For ΔBₙ = Bₙ₊₂ − Bₙ₊₁, **differentialFall** gives

    aₙ(s) − aₙ(0) = [ΔBₙ(s) − ΔBₙ(0)] / (h Q).

This removes motion already present without the source. The formula is exact at finite amplitude. The remaining currents depend on the full evolving profiles. It gives neither their sign nor a gravitational mass by itself. The surrounding field is allowed to react, but no binding condition selected f and g.

## 3. Why the old cloud cannot simply be carried along

Assume χ points along axis 2 at two consecutive layers. At the second layer let p = Ψ₂. The native update gives the two transverse components on the next layer,

    χ₀,next = −(2/361²) conj(p) L W₁
    χ₁,next = −(2/361²) conj(p) L W₂.

If p is nonzero everywhere and χ stays longitudinal at the third layer, both W components must be harmonic. A decaying harmonic component vanishes. For a real component with a positive peak, take the rightmost maximizer. Every neighbor must share the peak by positivity of all 18 weights, contradicting that choice. Apply the argument to both signs and both complex parts.

Consequently a localized transverse core with nonzero χ at an active site **forces a transverse χ component somewhere on the very next update**. This applies even with nonzero decaying tails under the stated wedge decay. It does not prove breakup or rule out a moving vector cloud. See [cloudKick](LightDeflection/BodyCloud.lean), [noArea](LightDeflection/BodyTail.lean), [cloudTurns](LightDeflection/BodyObstruction.lean) and the concrete **coreTilts** theorem.

Conversely [pinnedCharge](LightDeflection/BodyControl.lean) adds a strictly positive one-site phase charge with both fields axial. The wedge stays zero. Every site's excess stays fixed forever, even with changing longitudinal χ. This is an exact control for the claim that charge alone determines fall. It is not an electron identification.

## 4. How long does the matched calibration survive?

This test returns to the broad, locally matched [Stage 15 release](LightDeflection/MassRelease.lean). Count n from its release layer. The probe amplitude tends to zero first. Then take the source derivative at s = 0. The following is the analytic reduction to the two linearized rows used in Lean.

Write rᵢ = R − s Gᵢ, with G the C19 Green kernel. Let cₙ = αⁿ rᵢ and pₙ be the unperturbed axial regulator and matter at the site. The matched matter phase step is βᵢ = Tᵢ + i√(1−Tᵢ²), where Tᵢ = 1 − h²(rᵢ² + |pₙ|²)/2. In the exterior the axial χ load is K. Write U and V for transverse amplitude derivatives of Ψ and χ, respectively. Each fixed-time update uses only finitely many sites and polynomial operations in the real and imaginary parts. Differentiation at zero added amplitude is therefore local. The input perturbation is transverse, so the density derivatives initially vanish. The axial derivative remains zero by induction since the background wedge is zero and the axial component of the linearized adjoint vanishes. The second transverse polarization is unexcited. The active wedge derivative and rows from the native update are

    Yₙ = pₙ Vₙ − cₙ Uₙ
    Uₙ₊₁ = 2Tᵢ Uₙ − Uₙ₋₁ + (2/361²) conj(cₙ) L Yₙ
    Vₙ₊₁ = (2−K/361) Vₙ − Vₙ₋₁ − (2/361) L Vₙ
             − (2/361²) conj(pₙ) L Yₙ.

On a flat prepared stencil off the pole, the release gives (U₀,V₀) = (1,0) and (U₁,V₁) = (βᵢ,0) by Stage 15. Substituting eₙ = Uₙ − βᵢⁿ and vₙ = Vₙ gives the two error rows in [Tangent](LightDeflection/BodyCone.lean). The normalization by squared probe amplitude follows because the background wedge vanishes and the current is bilinear in the wedge. This paragraph supplies the analytic amplitude differentiation. Lean checks the two reduced rows onward, rather than a general automatic differentiation theorem for the nonlinear history. [BodyExtension](LightDeflection/BodyExtension.lean) checks the clock match, the local rotor recurrence near zero source and existence of the error evolution. Its extension away from weak sources carries no calibration claim.

1. The proposed leading wedge is −αⁿ rᵢ βᵢⁿ. At zero source it is spatially constant. Its first source derivative is a site-independent factor times Gᵢ on the exterior. The C19 sum kills both when the full stencil avoids the pole. [BodySheet](LightDeflection/BodySheet.lean)
2. Both error rows keep zero value and zero first source derivative by induction. The proof includes the feedback through χ and its own spatial sum. The neighborhood used in the induction grows one layer per update. [BodyQuiet](LightDeflection/BodyQuiet.lean) and [BodyCone](LightDeflection/BodyCone.lean)
3. On a protected link the normalized current has the same first derivative as the rotor expression −rᵢrⱼ Im[(conj(βᵢ)βⱼ)ⁿ]/(361 S), with S the ambient phase sine. Its derivative is n m (Gⱼ−Gᵢ)/R. Thus each extra update contributes the same slope. [BodyBeat](LightDeflection/BodyBeat.lean) and [BodyLink](LightDeflection/BodyLink.lean)
4. Summing the increment across a closed surface gives 12m/R by the existing Green identity. [stage15B](LightDeflection/BodyCalibration.lean) proves equality with the original Stage 15 slope and 0.34288 < m/F < 0.34289, where F is the outer-wave squared-speed factor used there. This is a calibrated charge response in that choice of units.

**Order of limits matters.** For every fixed finite n, **windows** constructs finite regions with sufficient clearance. The surface and preparation can grow with n. The observation must avoid the source pole and the edge of the broad preparation throughout its causal neighborhood. There is no uniform late-time estimate for one fixed patch, nonzero source or finite-amplitude pulse. There is no contradiction with the immediate cloud tilt for compact cores. The tilt can occur elsewhere, and the matched calculation discards higher orders.

## 5. What would settle the electron question?

The native observable uses a fixed chart u and native update interval h. An internal observer requires a χ-based clock and distance readout. If the readout changes in time, its own differences enter the acceleration. The ratio m/F does not resolve that conversion. No continuum equivalence principle, universal GM or deflection coefficient follows.

The next test needs a localized **vector** cloud on this same populated exterior. Select a rest family from the coupled equations, prove it retains a nonzero localized charge and control how much charge escapes. Separate translation from changes of shape and phase. Then evaluate the source-minus-control current difference in **differentialFall** over a common physical interval with the corresponding ruler and clock. Compare its weak-source slope with the surface result only after that estimate. A new optical normalization would be premature.

## Verification

The local build and compiled axiom audit passed for 268 modules, including 53 new theorems across 14 modules. All 15 dependency checks passed. Run `python -X utf8 check_pins.py` and `python -X utf8 verify.py` from the project root.
