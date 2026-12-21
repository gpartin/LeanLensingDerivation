# Stage 15D | A push, a release and a phase control

**A pair of neighboring sites can transfer charge inward on release. Changing only the transverse χ phases can stop that first transfer or reverse it.** All three experiments agree exactly when the source is absent. At each small source strength they share the same starting matter and χ phase charges. This is a preparation test. The source alone does not select among these initial fields.

## What the experiment measures

The test follows [the localized charge calculation](BODY_CALIBRATION.md) and [the finite retention test](TURNING_CLOUD.md). It uses the Paper 45 v40.5 native update, the same populated point background as the optical problem and no simulation. The far χ radius is R = 15.130466. A vacuum with χ tending to 19 would be a separate problem.

* At each C19 site the two complex three-component fields Ψ and χ evolve from two time layers. A site is an address. The center of the signed excess matter charge is X, evaluated over the full reachable set in a fixed coordinate u. The step is h = 1/19 and H = h². Charge index n uses layers n and n+1.
* An internal observer would compare waves using χ-regulated durations and distances. We can compare the launch response to a difference of local oscillation rates. A unit of u is a coordinate convention. Converting the result to internal distances and elapsed times along a moving body is open.
* A continuum mass calibration needs independent translational momentum, persistence of the object and a common normalization with light. The 34.29% broad surface result from Stage 15B still has its original finite-window scope. Neither that number for a localized electron nor a deflection coefficient of four follows here.

## 1. Set up the pair

Let i be the outer site and j its inner edge neighbor, C19 direction 15 with weight one. Choose u(j) − u(i) = 1. On the tested diagonal u(k) = −(k₁ − k₂)/2 and j₁ − j₂ > 0. This points toward the higher kernel value by the earlier Green function ordering. Write s for source strength, Gₖ for the kernel and dₖ = Gₖ/R for the fractional clock deficit per unit source. The background at k has axial components χ₂ = αⁿ rₖ and Ψ₂ = βₖⁿ √Pₖ, where

    rₖ = R − s Gₖ             Pₖ = pop(s,k)
    Cₖ = 1 − H(rₖ² + Pₖ)/2    Sₖ = √(1 − Cₖ²)
    βₖ = Cₖ + i Sₖ             Dₖ = Pₖ Sₖ / (rₖ Im α)

Here i in a complex number is the imaginary unit, α is the common unit χ rotor and Pₖ is the background matter intensity. At s = 0 write P and S for their common values Pₖ and Sₖ. The symbol a is a real transverse input and xₖ is a real push parameter.

Keep layer 1 equal to the background everywhere. Keep layer 0 unchanged outside the pair. On its two sites set

    Ψ(0) = (0, 0, 2√Pₖ − 2 Sₖ xₖ βₖ √Pₖ)
    χ(0) = (−a, 0, rₖ − α² Dₖ).

For either field F measure Im⟨F(n), F(n+1)⟩/h and subtract the background reading. The choice of Dₖ matches the two excess charges at Pₖ Sₖ/h initially. This is positive for weak sources. It is independent of a and xₖ and can vary with s. The real push changes a temporal difference without changing this charge. The two inputs are a chosen preparation. The update fixes everything after them.

See [launch](LightDeflection/PushLaunch.lean), [initial charges](LightDeflection/PushDose.lean) and [edge counting](LightDeflection/PushCount.lean).

## 2. Measure motion without gravity

At layer 1 all the fields are axial, so X₁ = X₀. At layer 2 the native update gives a single nonzero component available for transfer in W = χ × Ψ on each endpoint,

    W₁(k) = Tₖ βₖ (i + xₖ)     Tₖ = 2a √Pₖ Sₖ.

The subscript on W labels its vector component. Outside the pair W is zero at this layer. For xᵢ = 0 and xⱼ = p, define B = conjugate(βᵢ) βⱼ. The net link transfer and center response are

    J = Tᵢ Tⱼ (p Re B − Im B) / 361
    Q = (Pᵢ Sᵢ + Pⱼ Sⱼ)/h
    V = (X₂ − X₁)/h = 2J/Q
    A = (X₂ − 2X₁ + X₀)/H = 2J/(Pᵢ Sᵢ + Pⱼ Sⱼ).

Here Q is the total excess matter charge. The inner site gains 2hJ and the outer site loses the same amount. No charge outside the pair contributes at this reading.

With no source the result holds for arbitrary real pushes at both ends,

    V = μ(a) (xⱼ − xᵢ)          μ(a) = 4a² S / (19 × 361).

Equal pushes give zero. A differential push can produce either sign whenever a ≠ 0. This establishes one step of redistribution. A moving center of signed charge could still come from internal reshaping.

See [link current](LightDeflection/PushLink.lean), [response factors](LightDeflection/PushSlope.lean) and [center motion](LightDeflection/PushMotion.lean).

## 3. Price the push independently

The norm of the change in the axial Ψ temporal difference divided by h is K |xₖ|, with K = 2S√P/h. Choose as cost half the sum of the two squared changes in this field momentum. Writing Z = K/μ for a ≠ 0 gives the exact decomposition

    cost = (Z V)² / 4 + K² (xᵢ + xⱼ)² / 4.

At a specified V the least expensive push is equal and opposite at the two sites. This minimum is over the stated two-input family. The cost measures how much the starting data change. Equating it with kinetic energy or Z with the mass of an electron would require a separate proof.

See [minimumPush, optimalKick and resistanceLaw](LightDeflection/PushInertia.lean).

## 4. Does χ stay with the matter?

The difference between the χ and Ψ excess phase charges at a site starts at zero. After N updates it is exactly

    −2h Σ(m = 1 to N) [τₘ − τₘ(background)]     τ = Im⟨χ, Lχ⟩,

where L is the native C19 difference operator. The common interaction cancels in the subtraction. The direct coupling of χ to neighboring values can separate the two readings. For the original real transverse preparation, the readings agree through index 2 at each fixed site for sufficiently small s.

Follow the leading ray from i along repeated neighbor 17. At the site ℓ reached in n+1 such steps, the index n+2 matter excess is zero. The χ excess there is exactly

    −(2/361)^(n+1) r_ℓ Dᵢ Im(αⁿ) / h.

At n = 1, measured on layers 3 and 4, this is negative. Two consecutive readings on this ray cannot both vanish. Yet the absolute values have a finite sum, since r_ℓ ≤ 16 and |Im(αⁿ)| ≤ 1. Thus permanent pointwise equality fails even in the source-free case. The estimate controls one advancing ray. It leaves the total radiated charge, energy and persistence of a shared core undetermined.

See [separation](LightDeflection/PushSpring.lean), [leading step](LightDeflection/PushTip.lean), [exact trace](LightDeflection/PushTrace.lean) and [recurrence and summability](LightDeflection/PushGap.lean).

## 5. Release in the gravitational background

Set both pushes to zero. Define g = R² (1 − Stage2.slope), where the slope comes from the populated background. Differentiating the response at s = 0 gives

    A′(0) = F(a) (dⱼ − dᵢ)       F(a) = 4a² H g / 361
    Z F(a) = 2√P g
    A′(0)/μ(a) = (19 H g/S) (dⱼ − dᵢ)
               = d/ds [19 (arccos Cᵢ − arccos Cⱼ)] at s = 0.

The last expression is the change of the difference in the local matter oscillation rates. Dividing by the independently measured push response removes a from this expression. On the tested diagonal the original launch has strictly inward A for all sufficiently small positive s and fixed nonzero a. This derivative compares a family of preparations on their respective backgrounds. It includes the change in the preparation with s.

See [calibrated and inwardRelease](LightDeflection/PushGravity.lean).

## 6. Try to break the inference

Replace the layer-0 transverse component −a at k by −a zₖ, where zₖ = β(f(k)) conjugate(βₖ). This rotates the layer-2 W by zₖ. Each multiplier has unit magnitude. Every trial has identical layer 1, identical starting excess charges at each site and the exact same trajectory at zero source.

| Choice of reference f | Relative phase in W | First matter acceleration |
| --- | --- | --- |
| Each site uses itself | Original | A > 0 |
| Both use i | Zero | 0 |
| Exchange i and j | Reversed | −A < 0 |

These signs apply to the weak positive source and diagonal specified above. The controls deliberately change the transverse initial phases as functions of s. They do not establish opposite outcomes for identical data at a fixed positive s. Matching charges alone cannot fix the sign. The through-index-2 χ agreement was proved for the original launch among these three trials.

See [sameStart and rotatedW](LightDeflection/PushRotate.lean) and [identicalFreeTrial, controlTest and releaseSigns](LightDeflection/PushPhase.lean).

## 7. Hold the transverse inputs fixed as the source changes

The preceding controls vary the transverse phase with s. Could a fixed choice force inward motion if we also require the two phase charges to agree at first transfer?

Give each endpoint its own fixed real amplitude fᵢ or fⱼ in place of a. Leave the axial prescription unchanged. For every fixed push p and sufficiently small s the signed response factors exactly,

    A_f(p,s) = fᵢ fⱼ A_unit(p,s),

where the unit launch has both amplitudes equal to one. To see why, the middle layer is unchanged. Each endpoint supplies its own transverse factor to W on the next layer. The only active link multiplies one endpoint by the other. The starting charge used in the denominator is unchanged. The direct χ transfer still has zero phase torque on these early layers. The χ and matter excess charges agree through index 2 at each fixed site.

* Same signs give the inward first response. One zero amplitude shuts it off.
* Opposite signs give an outward first response. Flipping one sign also reverses the response to the fixed signed push. This changes the initial transverse state even without a source, unlike the controls in section 6.
* For either sign and nonzero product, divide the source derivative of A by the push derivative of hA at zero source. The product cancels exactly. The resulting ratio is the same local frequency derivative from section 5. The factor hA measures the change of center velocity across one update.

This invariance is limited to the fixed real family. The push is a signed change to the field input. Its response can itself be negative. Treating that response as a positive inertial mass would lose the sign information.

See [variedTogether, productLaw, productCalibration and oppositeRelease](LightDeflection/PushProduct.lean).

## Next test

Derive a preparation rule from the dynamics of one incoming localized body before it reaches the source. Track the charge and field energy remaining around the moving center, separately bound the escaping part, then measure the integrated response on that same trajectory. A rule chosen just to restore the inward sign would assume the result under test.
