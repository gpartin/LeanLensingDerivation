# Can the shared χ–Ψ equations determine the bending coefficient directly?

**The common source scale cancels. The remaining signal still matters.** The same field equations give a shorter comparison between a matter probe and a light pulse. They do not turn their two readings into a universal multiple of one another by phase cancellation alone. We have no value yet for the deflection coefficient, including its sign.

This calculation uses the populated v40.5 point history. The [empty-at-infinity encounter](ENCOUNTER.md) uses a different background. No coefficient, light speed or acceleration from that experiment enters here.

## 1. What is shared

The two experiments use the same source parameter s and the same [point history](LightDeflection/Point.lean) with its s = 0 control. The [light launch](LightDeflection/Packet.lean) and the [matter probe](LightDeflection/JointProbe.lean) are different freely evolving disturbances. A site carries complex Ψ and χ on two successive layers. A useful calculation on two complex amplitudes v and b is

    J(v,b) = Im(conj(v) b).

This measures their relative phase weighted by amplitude. [JointPhase](LightDeflection/JointPhase.lean) shows how J enters both the change between time layers and the χ spring acting between neighbors. The optical calculation uses just the transverse component χ₀, where the subscript here is a component index. The matter calculation sums over all components.

## 2. Matter reduces to two endpoint readings

Let h = 1/19, Q be the nonzero total excess matter charge, and u the fixed inward coordinate assigned to a site. Use the same definitions for the free body q and its axial reference r. On each history compute

    Tₙ = Σₖ J(χₙ,ₖ, χₙ₊₁,ₖ) / h
    Sₙ = −Σⱼ wᵢⱼ Σₖ J(χₙ,ₖ(i), χₙ,ₖ(j))
    Iₙ = Tₙ₊₁ − Tₙ + 2h Sₙ₊₁.

The neighbor weights are the original six face weights 2 and twelve edge weights 1. The [shared torque identity](LightDeflection/PushSpring.lean) cancels the explicit area force when the two phase balances are subtracted. The fields themselves still evolve with that force. [JointMatter](LightDeflection/JointMatter.lean) proves that Iₙ(q) − Iₙ(r) equals the change in excess matter charge at the site. Thus

    Dₙ = Σᵢ u(i) [Iₙ(q,i) − Iₙ(r,i)] / Q
    mean acceleration = (Dₘ₊ₙ − Dₘ) / (n h²).

D is the charge center's displacement in one update. The second formula averages n updates beginning at m. Every interior velocity cancels, including for a nonlinear probe. The sum covers the finite region the disturbance can reach. We still need the actual fields at those endpoints. The [weak derivative](LightDeflection/JointProbe.lean) keeps the derivative of Q when the preparation depends on s. Existence, survival and slow motion of the required body remain separate obligations.

## 3. Why the light calculation keeps an extra term

For a single link let x and y denote the transverse amplitudes at its ends. Choose any real reference phase rate ω. Write v = xₙ₊₁, b = yₙ₊₁, and define

    Eₓ = xₙ₊₂ − xₙ − iωv
    Eᵧ = yₙ₊₂ − yₙ − iωb
    Gₙ = (|yₙ|² − |xₙ|²) / 4
    Bₙ = Gₙ + Gₙ₊₁.

[JointLight](LightDeflection/JointLight.lean) proves the exact accumulated [carrier flow](LightDeflection/CarrierEnergy.lean) divided by its link weight over updates 0 through N−1.

    ω Σₙ J(v,b)
    + ½ Σₙ Re[b conj(Eₓ) − v conj(Eᵧ)]
    + B(N) − B(0)

The middle sum measures departures from pure phase rotation. Changing ω merely transfers a contribution between the first two sums. The answer is [independent of that choice](LightDeflection/JointAngle.lean).

Two checks constrain this shortcut.

* [A free-history counterexample](LightDeflection/JointTest.lean) has uniform middle-layer χ = (19,0,0) and Ψ = (19+19i,0,0). Set the earlier transverse χ to t at one site and zero elsewhere. The exact next transverse amplitude is the negative of the earlier one. Both the spatial phase term and the endpoint change vanish on an incident link to a distinct neighbor. Its carrier flow is −19 w t. Opposite signs of t give opposite energy flows. This tests a universal local identity only. The chosen data do not model a lens.
* [The populated pulse](LightDeflection/JointArrival.lean) gives a stronger preparation-specific check. At a plane whose crossing links start outside the launch patch, positive net transverse flow requires at least one endpoint and update for which no real ω can make the corresponding E vanish. With only phase rotation, a site starting dark on two layers would stay dark. This does **not** establish a nonzero signed sum of corrections after the pulse, or a nonzero derivative of that sum. The terms could cancel on integration.

## 4. One comparison to estimate

[JointAngle](LightDeflection/JointAngle.lean) uses two ordered planes upstream and two downstream for a symmetric launch at positive offset. At each plane it divides the accumulated sideways first moment by signed transmitted carrier flow. It takes the arctangent of the slope between the two centers. Inward is the incoming angle minus the outgoing angle in these outward-positive coordinates. Subtract the source-free reading. Symmetry and positive control denominators remove the first derivative of each normalization from the finite angular response.

Write Lᵢ for the finite angular derivative multiplied by calibrated impact distance, and Kᵢ for the finite mean acceleration derivative multiplied by the corresponding matter scale. The latter includes the chart and time conversion and r²/c∞². The index i labels a matched observation, not a site. The calculation takes these positive conversion scales as inputs. Their physical validity has to be shown using the same χ-regulated clocks and rulers.

[directRatio](LightDeflection/JointRatio.lean) proves that for Kᵢ ≠ 0 the weak limit of the ratio of the two scaled, control-subtracted signals is Lᵢ/Kᵢ. The derivative of any common differentiable source conversion fixing zero with nonzero slope cancels. The choice of source units cannot select the coefficient.

[JointLimit](LightDeflection/JointLimit.lean) works with any candidate c. If the consistently scaled matter estimates converge to a positive K, it is sufficient to estimate one signed discrepancy

    Δᵢ(c) = (ds/dσ)ᵢ [Lᵢ − c Kᵢ].

Its convergence to zero is equivalent to convergence of the scaled optical estimates to c K. The ratio then tends to c. This is a conditional reduction. No argument sets Δᵢ(4) to zero. Four enters only as the value to test.

## What still decides the result

An open question is survival of a measurable signal under refinement in the populated exterior. A positive finite reading is insufficient. Bound the signed change of the optical correction and endpoint terms under the actual launch. Control returns, conversion and pulse spreading before identifying the two measured slopes with the escaping direction. Establish a positive slow-body calibration on the same background. The signed charge center can include escaping charge.

The abstract limit accepts a specified filter. Applying it to physical measurements requires the order of limits, with calibrated geometry held fixed in refinement, complete scattering at fixed impact and only then the far comparison. An arbitrary sequence of finite windows cannot certify those operations. Neither a geodesic law nor a fitted weight was used. All calculations are analytic.

### Provenance

The [manifest](lake-manifest.json) records the dependency revisions. The calculation extends the local working tree of LeanLensingDerivation at 330cf96f23d1d8394564776c45533498a5e6c3d8. It reuses [charge conservation](LightDeflection/BodyCharge.lean), [body motion](LightDeflection/BodyMotion.lean), [carrier crossings](LightDeflection/CarrierPass.lean) and [control symmetry](LightDeflection/CarrierHeading.lean). No dependency revision changed.
