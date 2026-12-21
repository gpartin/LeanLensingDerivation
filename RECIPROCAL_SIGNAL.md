# Measuring passage through the populated exterior

[Earlier receiver estimates](DOWNSTREAM_SIGNAL.md)

Both stations detect the launched pulse at every finite resolution. The first arrival contributes vanishingly little to the scaled reading as the grid is refined. The remaining question is how much of the pulse follows that first arrival. This is a source-free calibration. It supplies neither a bending angle nor a gravitational mass.

## One experiment fixed before evaluating the coefficient

* Take integer n ≥ 1, refinement a = 1/n, native tick h = 1/19 and depth z = i₁ + i₂ for site i = (i₀,i₁,i₂). Use D = 76 and N = Dn, giving four scaled update-time units. This is an acquisition choice independent of K and L. The proofs allow general D. The shorter D = 2 control below isolates the first arrival.
* Use the existing [packet](LightDeflection/Packet.lean) with exampleLaunch, transverse amplitude 1, axial bias √360 and incident χ norm 19. For prepared layers j = 0,1 the phase is az − j θ(a), where θ is the existing Maxwell step angle. In scaled lattice coordinates the wave vector is (0,1,1) and the wavelength is √2 π. Use the incident wave on z ≤ 0 inside |iᵣ| ≤ (D+3)n for every coordinate r, and blank vacuum elsewhere on that side. On z > 0 use the populated Stage2 history at zero source strength. Its axial matter remains present. Evolve freely after preparation.
* This is a finite rectangular envelope with a sharp interface. The outer faces are too far away to influence either central record during the window. The interface itself remains in the problem. No smooth-edge or uniform physical energy bound is assumed.
* Put station m at (0,m,m), with m = n for A and 2n for B. The separation is two scaled depth units, or √2 in the coordinate norm. Both stations start outside the incident support. These coordinates label experiments. The physical ruler must still follow from wave travel. See [RangeShot](LightDeflection/RangeShot.lean).
* Repeat with the whole preparation inverted by i ↦ (0,3n,3n) − i. This exchanges the two stations. The reverse shot is a separately prepared solution, with no mirror or turnaround delay. The symmetry is used only for the control. See [Reciprocal](LightDeflection/Reciprocal.lean) and [Orientation](LightDeflection/Orientation.lean).

## Record both stations with their actual clocks

At station m let I be the sum of the squared magnitudes of the first transverse components in the two fields. Subscript 0 denotes a component here. U is the local elapsed time from the first prepared layer, S is the center of the reading in that time and T is the scaled transit estimate.

    Iₘ(k) = |χ₀(k+1)|² + |Ψ₀(k+1)|²
    Uₘ(k) = h Σ_{j=1}^k √density(χ(j)) / 19
    Sₘ    = Σ_{k=0}^N Iₘ(k) Uₘ(k) / Σ_{k=0}^N Iₘ(k)
    T     = a (S₂ₙ − Sₙ)

The blank axial control gives zero transverse reading. [TransitRecord](LightDeflection/TransitRecord.lean) and [Reciprocal](LightDeflection/Reciprocal.lean) prove both denominators positive for D ≥ 2. Averaging forward and reverse intervals cancels arbitrary additive offsets that stay fixed at each station. A drifting offset would require another estimate. Each finite stamp is differentiable in source strength at zero provided the sampled control clock densities stay nonzero. There is no uniform differentiability claim.

[TransitClock](LightDeflection/TransitClock.lean) places Sₘ between Uₘ(m) and Uₘ(N). Write Eₘ(k) = Uₘ(k) − hk χref/19. With bars denoting the same intensity-weighted averages, the exact control identity is

    T = a h (χref/19) (k̄₂ₙ − k̄ₙ) + a (Ē₂ₙ − Ēₙ).

The bounds overlap. They leave the sign of T undetermined. A shifting pulse shape can move its center independently of signal travel.

## Reduce the calculation to one spatial coordinate

[DepthUpdate](LightDeflection/DepthUpdate.lean) groups the 18 neighbors by depth offset. Their weights at −2, −1, 0, 1, 2 are 1, 8, 6, 8, 1. The same-depth terms cancel in the difference operator, leaving

    Δ⁺ f(z) = 18 f(z) − 8 [f(z−1) + f(z+1)] − f(z−2) − f(z+2).

Apply this to χ and to W = χ ∧ Ψ, retaining the original coupled kicks and two-layer update. [SlabSeed](LightDeflection/SlabSeed.lean) proves the initial match using the uniform control. [SlabGuard](LightDeflection/SlabGuard.lean) propagates it by locality. [LineRecord](LightDeflection/LineRecord.lean) proves identical powers, clock readings and stamps at the two stations. This reduction is exact for the guarded control window. A gravitational perturbation can break the symmetry.

## Separate passage from a local response

[DepthFlux](LightDeflection/DepthFlux.lean) uses the signed χ carrier link flux f from [CarrierEnergy](LightDeflection/CarrierEnergy.lean). The depth-two links cross two cuts. For the cut just before z the flux per planar cell is

    Fₖ(z) = 8 fₖ(z,z−1) + fₖ(z,z−2) + fₖ(z+1,z−1).

Take one representative per depth from 2n through 4n−1. Let H(J) be their total stored carrier energy, and Xₖ their net transfer into the carrier on update k. Let P and Q be the sums of Fₖ(2n) and Fₖ(4n) for 0 ≤ k < J ≤ Dn. [FluxStep](LightDeflection/FluxStep.lean) and [StripRecord](LightDeflection/StripRecord.lean) telescope the exact local law. [StripBound](LightDeflection/StripBound.lean) proves H₀ = 0 for n ≥ 2, including the neighboring links, and gives

    Q = P + Σ Xₖ − H(J)
    P − Σ max(0,−Xₖ) − H(J) ≤ Q ≤ P + Σ max(0,Xₖ).

This budget concerns one transverse χ carrier per planar cell. It does not identify the detector intensity with signed flux or cover every radiative mode. Even a substantial local reading could reflect energy stored or converted nearby.

## First missing estimate

[LateWeight](LightDeflection/LateWeight.lean) proves that all samples before k = m vanish and the scaled contribution of the first sample tends to zero, uniformly along sequences n ≤ m ≤ 2n. Indeed [PulseStation](LightDeflection/PulseStation.lean) and the intensity bound give a Iₘ(m) ≤ a (1/20)²ᵐ. At D = 2 the entire scaled far record therefore vanishes in the limit even though every finite denominator is positive.

For D = 76 prove or disprove the following for both m = n and m = 2n, using the exact depth recurrence above.

    liminf_{n→∞} (1/n) Σ_{k=m+1}^{76n} Iₘ(k) > 0

This is necessary for the chosen normalized signal. Also show that the surviving reading follows forward transport. The budget would certify positive scaled carrier passage if the scaled incoming sum exceeded the scaled losses and final storage by a fixed positive margin. That sufficient estimate is open. Its failure alone would not rule out passage. Even with survival, the weighted time difference must converge with controlled clock corrections, window dependence and physical scaling before a positive reference speed can be claimed.

## Reuse check

The local Maxwell radiation and transport proofs describe the incident wave. Metric’s exact front gives finite arrival. Dark Matter’s central delays and dent echo concern finite shots or a front. Dark Energy’s pulse readings concern prepared axial shots, and the earlier transverse persistence argument needs a guard and forward response. Redshift’s released-packet evidence is an input. None of the local results inspected supplies the simultaneous growing-distance, growing-time estimate on this populated control. The uniform linearized branch slopes in [ForwardSlope](LightDeflection/ForwardSlope.lean) cannot supply that nonlinear estimate either. No simulations were used.
