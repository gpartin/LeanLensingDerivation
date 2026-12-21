# Does the shared phase change give a match?

19 December 2026 · [Lean proof](LightDeflection/SharedShear.lean) · [Accumulated readings](ACCUMULATED_RESPONSE.md)

**Open.** A common term in the actual equations has been identified. It enters the light and matter measurements through different projections. Neither an equality nor a surviving mismatch at the physical scale follows from this term alone.

## One interaction, two measurements

Imagine marking each site with a rotating hand. A uniform turn of every hand leaves the interaction unchanged. A difference in how fast two hands turn changes the force between their sites. The first question is whether our measurements of light and matter count that change in the same way.

Use the native complex fields and the directed C19 action. At one fixed state x write W = χ ∧ Ψ. For sites i and j let

    Uᵢⱼ = −adj(Ψᵢ, Wⱼ) / 361
    αᵢ = −H g dclock(i) / S
    Zᵢⱼ = i₍imag₎ (αⱼ − αᵢ) Uᵢⱼ.

U is the area contribution to the neighbor term in the χ equation before the common factor 2 h² and stencil weight. The functions H, g, dclock and S are the [existing oscillator constants and clock response](LightDeflection/MassScale.lean). The source derivative of the background phase is α off the origin by [rotorDerivative](LightDeflection/ChargeReversal.lean). At the origin the split uses the same reference function with an exact remainder. It does not extend the off-source phase theorem there.

`relative` and `phaseRate` differentiate U under the change Ψᵢ ↦ (1 + i₍imag₎ s αᵢ) Ψᵢ at zero. This is a way to separate the derivative. It imposes no new evolution. Only the difference αⱼ − αᵢ survives. The term involving i itself vanishes.

**Matter.** At either endpoint use the zero-source mixed matter state. With the real inner product of complex amplitudes, `contraction` proves

    −Σₖ ⟨i₍imag₎ χᵢₖ, Zᵢⱼₖ⟩ = −(αⱼ − αᵢ) Re(Wᵢ† Wⱼ) / 361.

This is precisely the earlier current shear. Reversing i and j negates it. In the inward current, reversing the bond also negates the coordinate difference, so the two oriented terms add. This statement applies to a pair when both directions are counted. The all-component unweighted cancellation is not a claim that the observed light cancels.

**Light.** Use its own zero-source launch at layer t = n+1. The explicit phase contribution to the transverse χ force increment is

    Fᵅₙ(i) = 2 h² t Σ_d w_d Zᵢ,ᵢ₊d,₀.

The launch has W = 0 at layer 1, so this contribution vanishes on the first update (`launchNull`). That says nothing about its size later. The full derivative splits exactly into Fᵅ and the derivative of the remaining kick (`driveSplit`, `actual`). The latter retains the on-site, direct spring and remaining area response. The accumulated measurement Hᵅ applies the [existing signed optical kernel](LightDeflection/Accumulated.lean) to the reflected half-difference of Fᵅ. It uses component 0, both ends of each crossing bond and all four normalized planes. It does not perform the three-component matter contraction.

## A quantitative comparison

Let P be the independent matter reading in the same normalization as the accumulated light reading H. At u = start+1 and v = u+count, let A(t) denote the summed matter shear above including inward displacement and bond weights. With the previously derived scale B = 38 R² (T/ρ)² / Q,

    Pᵅ = B [v A(v) − u A(u)] / count
    G  = Hᵅ − Pᵅ
    H − P = G + (Hᵣ − Pᵣ).

G needs the two distinct control histories and the specified source profile. Hᵣ and Pᵣ still depend on the true weak-source derivatives. The matter term retains the post-transient start. No electron oscillation is discarded by time averaging.

`lightBound` applies the four-plane inequality only to the remaining odd force. `endpointBound` and `bodyBound` bound the two remaining area-current derivatives using the control area and the remaining area variation on the causal patch. Any common phase can be removed independently at each endpoint without affecting the current (`gauge`). Write the resulting bounds as Eₗ and Eₘ. Lean proves

    |(H − P) − G| ≤ Eₗ + Eₘ.

For the physical residual at four, divide both sides by √2. The following are conditional tests for aligned readings on the same admissible family.

* If Pᵅ tends to a positive p and Eₘ vanishes, the independent matter calibration tends to p/(4√2) by `fromMatter` and `Accumulated.calibrated`.
* Given a positive finite limiting P, if Eₗ + Eₘ vanishes, the ratio tends to four exactly when G tends to zero (`compare`).
* Given the same positive calibration, if |G| exceeds Eₗ + Eₘ by a fixed positive amount arbitrarily far along the family, that family cannot converge to four (`exclude`). This works even when the errors do not vanish.

The existing results establish neither limiting test on the physical family. The bounds are sufficient tests and can be loose. The unresolved calculation is the signed size of the two remaining responses relative to G, together with a positive calibration of localized motion and a surviving forward signal under the limits. A match of finite charge and centroid readings alone would not establish those physical identifications.
