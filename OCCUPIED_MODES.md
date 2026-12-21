# Stage 14w · What can travel through the populated background?

**The two-site launch has a nonzero initial reading in every one of four transverse time modes at its carrier wavelength.** In the linearized uniform medium, two carry the Stage 14v transverse χ current forward and two carry it back when considered separately. The complete pulse is a superposition over spatial frequencies and the actual fields keep interacting. The sign of the outgoing angle remains open.

## Scope and reuse

This calculation keeps the v40.5 / FlatV37 action, native time step and both complex fields. It uses the upstream launch from [Stage 14v](CARRIER_PASSAGE.md). Turning the point-source strength to zero leaves a populated rotating background downstream. It does not remove the interface. The uniform medium used to compute the modes is the unspliced reference history. The two-site launch itself is spliced.

| Existing result | Role here |
| --- | --- |
| LeanGravityDerivation Stage2 | Fixes the axial history, radius, population and the two temporal rotations. |
| LeanMetric `uniform_symbol`, `wave_step`, `shared_pair`, `roots`, `reference_pair` and `score` | Supplies the action's transverse tangent system, the rotating frame, two visible phases for 0 < L ≤ 24, and the detector on two consecutive layers. |
| LeanMaxwellDerivation `Wave.spatial_balance`, `phase_exact`, `symbol_ceiling` | Gives the incident spatial eigenfunction, vacuum update phase and lattice frequency bound. |
| Lensing `pair`, `reach`, `packet` and `Carrier.flux` | Supplies the actual initial data, finite aperture and the exact transverse energy current. |

Earlier finding V405-MAXWELL-3D-20261216 covers a prepared vacuum family. V405-POPULATED-OPTICAL-C19-FLUX-20261211 uses a different background with stationary χ and transverse matter. Here χ and Ψ are aligned and both rotate. A gapless result for the other preparation cannot select the propagating mode here. The two eigenvalues from [the leading edge](DYNAMIC.md) concern the spatial spring matrix at a site. Time evolution also needs the two previous amplitudes.

## 1. Identify the background

[OccupiedLaunch](LightDeflection/OccupiedLaunch.lean) proves that the metric reference matches the gravity history at source strength zero for every site and time layer. Let r = 15.130466 be the axial χ amplitude, p = √bath the Ψ amplitude, h = 1/19 the time increment and n the layer number. The background fields have axial components r αⁿ and p βⁿ. The rotation factors α and β have modulus one.

    mχ = p² + 3(r² − 361)⁵ / 19⁸
    mΨ = r² + p²
    rotor(m) = 1 − h²m/2 + i h √[m(1 − h²m/4)]
    α = rotor(mχ)            β = rotor(mΨ)

These two clocks matter even when the point mass has been switched off. A change in the transverse coordinate can move the other field on the following update.

## 2. Derive the time modes

Remove each background rotation before comparing amplitudes. Write u and v for the transverse χ and Ψ coordinates in that frame. L is the C19 spatial symbol, the weighted response of the spring to one spatial frequency. For a small perturbation of the uniform medium, the coupled update is

    α uₙ₊₂ = A uₙ₊₁ + C vₙ₊₁ − conj(α) uₙ
    β vₙ₊₂ = B vₙ₊₁ + C uₙ₊₁ − conj(β) vₙ

    A = 2 − h²[mχ + L(1 + p²/361)]
    B = 2 − h²[mΨ + Lr²/361]
    C = h²Lpr/361

Here B denotes the second diagonal entry of the update. The action parameter B remains one. For nonzero L, C is positive, so neither coordinate alone can sustain a nonzero harmonic solution. If z multiplies both rotating-frame amplitudes at each tick, eliminating them gives

    (α z² − A z + conj(α)) (β z² − B z + conj(β)) − C² z² = 0.

[OccupiedPhases](LightDeflection/OccupiedPhases.lean) obtains two positive and two negative phase representatives for every 0 < L ≤ 96. [OccupiedCount](LightDeflection/OccupiedCount.lean) proves these are distinct roots and exhaust the fourth-degree equation. All four have |z| = 1. This is a statement about a transverse linearization. It gives no stability theorem for other coordinates or the nonlinear pulse.

For the launch direction (0,1,1), the exact spatial symbol is

    L(e) = 32(1 − cos e) + 4(1 − cos 2e)
    L(π/3) = 22.

The launch scale e is the phase increment per single depth unit. At this value `nativeMode` realizes every root on the actual infinite C19 stencil in the tangent update. `zeroSlope` proves that a differentiable relative phase passing through zero has zero slope there. This statement concerns a branch through zero at the native step. It does not assign zero propagation speed to a finite-wavelength pulse.

## 3. Determine which way each component transports energy

At the selected wavelength let the time multiplier in laboratory χ be Z = αz. Let the upstream neighbor have spatial multiplier k relative to the receiving site. For a depth difference d of one or two, k = exp(−i d π/3). For nonzero middle amplitude U the [Stage 14v current](LightDeflection/CarrierEnergy.lean) reduces exactly to

    J = 2 w |U|² Im(Z) Im(k),

where w is the positive link weight. This signed work is positive into the downstream site. [ModalFlux](LightDeflection/ModalFlux.lean) proves the spatial ratio, current identity and signs on both kinds of crossing link.

| Rotating-frame phase x with z = exp(i x) | Number | χ current of each isolated mode |
| --- | ---: | --- |
| −π < x < 0 | 2 | Forward across the detector |
| 0 < x < π/2 | 2 | Back toward the launch |

The lab rotation is essential to the sign proof. None of the four has the vacuum χ time multiplier at this same spatial frequency. A direction along the launch axis does not determine which way the beam turns sideways. A sum of waves also has interference terms in its quadratic energy.

## 4. Test the launch without imposing free propagation

[LaunchScores](LightDeflection/LaunchScores.lean) projects the two prepared layers onto the launch frequency. Both sites add in phase. With the time origin at the second layer, the first two rotating-frame χ readings are 2α exp(iφ) and 2, where φ is the vacuum phase per update. Both transverse Ψ readings start at zero. The projection uses sums over the causal support, with no time or spatial truncation beyond that support.

For each root the two-layer score uses a left eigenvector (U,V). A score is a complex amplitude with an arbitrary eigenvector normalization. Comparing its size between modes would require an energy normalization. The theorem `allLaunch` proves that every score is nonzero initially for every source strength. A nonzero initial score does not establish transmission into the corresponding mode.

[ModalDrive](LightDeflection/ModalDrive.lean) then applies the homogeneous update to the measured amplitudes and subtracts its prediction from the actual next layer. Call these two differences Rχ and RΨ in the rows as written above. They include all departures from the uniform linear reference. With S the score,

    conj(z)ᴺ S(N) = S(0) + Σₙ₌₀…ᴺ₋₁ conj(z)ⁿ [U Rχ(n) + V RΨ(n)].

This exact finite identity also works through the splice and nonlinear region. The residual has been defined by the difference of updates. It has yet to be bounded from the forces. If the complex drive sum converges and its limit cannot cancel S(0), the demodulated score survives. That criterion is conditional.

## Validation and limits

Run `python -X utf8 check_pins.py` and `python -X utf8 verify.py` at the repository root. The new proofs use exact algebra, root existence, finite sums and limits in Lean. They require no simulated trajectories or external interval premises. The finite readings reported in Stages 14t–14v retain their separate external status.

The next calculation should express the drive using the actual χ and Ψ forces and bound it for the two forward modes. The [V2 report](V2.md) lists the other requirements for a full-pulse result.
