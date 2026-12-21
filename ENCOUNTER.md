# Does a passing pulse turn toward the source?

**The direction is still open for a pulse passing to one side.** We can now calculate the first-order change in a full-width direction reading through any finite number of updates, including the return from the center. For a mirror-symmetric launch, only the change in sideways flow at two stations needs a sign. The source-free sideways flow cancels exactly. A symmetric pulse aimed straight at the source has zero net sideways turn for every observation duration. That check says nothing about whether the two halves individually converge.

This is the separate [v40.5 empty-at-infinity preparation](EMPTY_INFINITY.md). The other calculation uses a populated background. None of their open conditions is marked complete by this calculation.

## 1. Follow one pulse without resetting it

Take the same finite launch patch A at every observation time. On the first two layers put the Maxwell carrier in A, retain the axial clock change everywhere and retain the source matter. Thereafter both fields evolve freely, including at the patch edge and at the origin. Compare with identical launch data at zero source strength. The unilluminated source has only axial χ, so its transverse carrier reading vanishes. The earlier [protected-window result](LightDeflection/EmptyWindow.lean) excluded signals from the origin and launch boundary. We drop both exclusions.

The sites store the original complex fields χ and Ψ on consecutive layers. The central matter density grows in proportion to the strength s, so its amplitude starts like √s. Trying to differentiate that amplitude at zero fails. Instead write Ψ = √s U. The [initial data](LightDeflection/EncounterLoad.lean) give a regular U with initial density per unit strength 12/19 at the origin and zero elsewhere in the zero-strength limit. U is a calculation variable. The zero-strength physical matter is zero.

[scaledStep](LightDeflection/EncounterScale.lean) and [restoreRun](LightDeflection/EncounterReg.lean) prove equality to the original discrete update for s ≥ 0, including at zero. [allRegular](LightDeflection/EncounterReg.lean) proves differentiability of the rescaled history at each finite layer. The physical strength derivative is taken from the right.

## 2. Identify what can change the light

Write C = χ at zero strength and X = ∂ₛχ at zero strength. Let U denote the normalized matter evaluated there. At each site set

    H = 3 (|C|² − 361)⁵ / 19⁸
    H′ = 15 (|C|² − 361)⁴ (2 Re Σₖ Cₖ* Xₖ) / 19⁸
    D = −|U|² C + (2/361) adj(U, Δ(C ∧ U))

Here Δ sums center minus neighbor values with the original C19 weights. The wedge and its adjoint are the [existing field coupling](LightDeflection/Native.lean). The star indicates conjugation. With h the original time step, evaluate the right side on the middle layer.

    Xₙ₊₂ − 2Xₙ₊₁ + Xₙ = h² (−2ΔX − H′ C − H X + D)ₙ₊₁

[rateLaw, driveLaw and slopeLaw](LightDeflection/EncounterForce.lean) justify this differentiation. [localLaw, matterCone and noLocalGain](LightDeflection/EncounterCone.lean) apply it throughout the encounter. The normalized matter cannot reach beyond n neighbor expansions from the origin on layers n and n+1. Outside that region D vanishes. If the control also has |C|² = 361 there, both restoring terms vanish and only propagation remains. A change arriving from elsewhere can still pass through. A finite pulse can disturb |C|² near its edges. Removing those terms throughout the pulse would assume away a possible contribution.

## 3. Compare directions before and after

For a launch centered at positive lateral coordinate i₁−i₂, inward points toward decreasing i₁−i₂. Use two layers of constant longitudinal coordinate i₁+i₂, one upstream and one downstream. At update n collect the [carrier bond flow](LightDeflection/CarrierEnergy.lean) along the equally scaled forward and inward axes over the whole layer. [noLostFlow](LightDeflection/EncounterScan.lean) proves that every omitted site beyond n+2 expansions of A contributes zero for a valid source. This covers the width for that observable, including waves that return.

Let F and Y be accumulated forward and inward readings, respectively, through N updates. A prime denotes change per unit source strength at zero. For F > 0 the local direction reading is arctan(Y/F) in radians. [bearingSlope and netSlope](LightDeflection/EncounterAngle.lean) give

    θ′ = (F Y′ − Y F′) / (F² + Y²)
    turn′ = θ′out − θ′in

The measured change also subtracts the source-free turn. A launch can have an initial tilt or an incoming response. Counting only the outgoing one could mistake either for deflection.

[Mirror invariance](LightDeflection/EncounterMirror.lean) and [cleanControl](LightDeflection/EncounterLimit.lean) show that at s = 0 a reflection-symmetric patch has Y = 0 at every depth and cutoff. Thus θ′ = Y′/F. The forward derivative drops out exactly. For a patch centered on the source, the same cancellation holds with the source present. For an offset patch the source breaks that symmetry.

## 4. What survives after the pulse?

[passageLimit and inwardTest](LightDeflection/EncounterLimit.lean) assume that the forward control totals and first-order inward totals converge at each fixed station, with positive forward limits. Write F and Y′ below for those totals. A positive margin in the first-order turn for all sufficiently late cutoffs is then equivalent to

    Y′out Fᵢₙ > Y′in Fₒᵤₜ.

In words, after accounting for how much light passes each station, the downstream pulse must gain more inward motion than the incoming pulse already had. Convergence of the forward derivative is unnecessary for this symmetric case. The proof takes the derivative at finite N first. It does not exchange an infinite time limit with differentiation.

**The first unresolved calculation** is to bound the late signed contributions to those sums for an offset launch, including the central coupling and the changing restoring force. Symmetry alone cannot give the sign. Even a positive finite record could be reversed by late arrivals.

## 5. What would count as four?

This detector sums a signed local carrier flow. It mixes returns with outward travel and has no automatic identification with the unique escaping direction measured by an internal observer. Establish that identification using [outgoing and returning energy](LightDeflection/FlightReturn.lean), control mode conversion and calibrate distances and times in the same far field. Keep physical impact distance b and launch geometry matched during refinement. The integer reflection center is not the measured b.

Obtain the far incoming and outgoing directions at fixed b before extracting the large-b optical length L = lim b θ′net. Independently measure K = lim (r²/c∞²) ∂ₛ aᵢₙ from freely moving slow matter in this same source family. Here r is the observer's distance, c∞ the far signal speed and aᵢₙ the source-induced inward acceleration. The comparison is L/K with positive K. The inverse-distance clock change supplies neither the angle nor that independent calibration. No numerical coefficient has been inserted or derived.

## Reused proofs

The proof starts from [C19Core](https://github.com/gpartin/C19Core/blob/256162ba4119650411258c4776638458ad21a481/C19Core/Compatibility/Infinite.lean) at 256162ba, [Gravity](https://github.com/gpartin/LeanGravityDerivation/blob/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d/LeanGravityDerivation/Stage2.lean) at dc0c63d3, [Maxwell](https://github.com/gpartin/LeanMaxwellDerivation/blob/8ba1c40fa36fa88d01a8c658680f2f33d920c64f/LeanMaxwellDerivation/Radiation.lean) at 8ba1c40f and Metric at baecb6ed. The full pins are in the [manifest](lake-manifest.json). The new calculation reuses [locality](LightDeflection/EmptyPatch.lean), [field variation](LightDeflection/Variation.lean), [density response](LightDeflection/ForceTangent.lean), [reflection](LightDeflection/Mirror.lean) and [axis reversal](LightDeflection/PairLedger.lean). No simulation or fit was used.
