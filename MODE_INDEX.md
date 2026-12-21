# Can a speed gradient decide the direction of bending?

20 December 2026 · [Lean proof](LightDeflection/ModeIndex.lean)

**The shortcut fails as a one-speed explanation.** Two forward modes on the same populated background already have different group speeds. In the local dispersion calculation their phase speeds respond in opposite directions to the same source. The full equations also change the phase on bonds between sites. That effect enters at first order. The local comparison alone cannot determine the outgoing energy direction.

## Audit from the action

We keep Paper 45 v40.5 / V3.7, the native complex χ and Ψ, directed C19 area bonds, χ spring and centered update h = 1/19. In this calculation speed means depth labels per update. The depth coordinate is i₁ + i₂. An internal speed measured with a physical ruler and clock requires a separate calibration.

| Existing derivation | What it supplies | Boundary |
| --- | --- | --- |
| C19Core and the Maxwell, Lorentz and C19FieldSectors results | The launch symbol and the vacuum χ wave | Setting the source to zero in Gravity leaves a rotating Ψ population. Removing Ψ changes the next χ update. See [the vacuum audit](SHORTCUT_AUDIT.md). |
| Gravity Stage2 and [OccupiedLaunch](LightDeflection/OccupiedLaunch.lean) | The source-dependent amplitudes and rotations, with the uniform control matched exactly | The point source has a separate term at the pole. This audit compares sites off the pole. |
| Metric, [occupied modes](OCCUPIED_MODES.md) and [group velocity](LightDeflection/GroupVelocity.lean) | The transverse tangent matrix and the derivative of its two forward branches | Metric's exterior vacuum result uses different loads. A uniform symbol is exact on a uniform reference. Applying it at a site of a varying history is a local comparison. |
| [LaunchTransfer](LightDeflection/LaunchTransfer.lean), [SpeedGap](LightDeflection/SpeedGap.lean) and [pulse timing](PULSE_SPEED.md) | The two forward group speeds and initial mode excitation at the launch pitch | The two-site pulse contains other frequencies. Initial projection and the timing of a selected narrow packet do not determine escaped energy. |
| [ClockBend](LightDeflection/ClockBend.lean), [SharedShear](LightDeflection/SharedShear.lean) and [PulseArm](LightDeflection/PulseArm.lean) | Sign of the clock difference, the relative phase term and the four-detector observable | The weight and sign of this term after contraction with the propagating fields remain dynamical questions. |

The earlier [audit of the wave standard](WAVE_STANDARD.md) and [shortcut audit](SHORTCUT_AUDIT.md) had already excluded transferring a vacuum speed unchanged. The new calculation varies the populated symbol itself. It does not launch a second experiment or simulate a trajectory.

## Speed from the two fields

Let s denote the source strength, Gᵢ the C19 Green function, r the local χ amplitude, and p the local Ψ amplitude. The pole is excluded. The population balance gives

    r = r₀ − s Gᵢ                  r₀ = 15.130466
    p² = K − w(r²)               w(u) = 3(u − 361)⁵ / 19⁸
    K = bath + w(r₀²)            p₀ = √bath

The axial χ clock α has fixed load K. The Ψ clock β varies with the local load r² + p². For a load m, the rotation has real part 1 − h²m/2 and positive imaginary part h√[m(1 − h²m/4)]. We hold the frequency y in the rotating frame fixed when comparing sites. Since α is common, the χ carrier frequency in the original frame is then fixed as well. The two modes are evaluated at their own reference frequencies for the same spatial pitch. They do not share a single incident frequency.

The local comparison takes the actual coefficients at one site and uses them throughout a uniform tangent equation. Let k be spatial phase per depth label. Define

    L(k) = 32(1 − cos k) + 4(1 − cos 2k)       t = h² L(k)
    A = 1 + p²/361       B = r²/361       M = rp/361
    J(c,y) = 2 [Re(c)(1 − cos y) − Im(c) sin y]
    a = J(α,y)           b = J(β,y)
    U = a − tA           V = b − tB
    F = U V − (tM)² = 0.

These labels A and B are entries of the transverse matrix. The action parameter B stays one. Eliminating either transverse amplitude gives F. A mode is a way the two fields can move together. Different roots give different motions even though the local field values are identical.

[ModeIndex.groupLaw](LightDeflection/ModeIndex.lean) differentiates this equation in y at fixed material coefficients. On a differentiable branch with nonzero denominator, the group speed is

    v = 1/(dk/dy)
      = h² (32 sin k + 8 sin 2k) (A V + B U + 2t M²)
        / [Jᵧ(α,y) V + Jᵧ(β,y) U],
    Jᵧ(c,y) = −2 Im(c exp(−iy)).

This is the speed associated with the envelope of nearby frequencies on that branch. The phase speed y/k follows a crest in the rotating frame. They need not change together. The theorem `groupAtSource` constructs the local frequency derivative for sufficiently small source strengths at each fixed site. At zero source and k = π/3, `atControl` recovers the previously timed law. The earlier rigorous bounds give v_low > 0.086 and 0 < v_high < 0.042. These are inequalities in native units. No claim is made that the derivative of group speed with source strength has the sign of the phase response.

## Which side accumulates phase?

At the control pitch k₀ = π/3, L = 22. Let z be the signed Ψ-to-χ transverse amplitude ratio from the eigenvector, t₀ = 22h² and ℓ = w′(r₀²). Let δ denote the derivative per unit local source sGᵢ at zero. The theorem `rates` retains all three changes in the material matrix and the Ψ clock. Write β₀ = C + iS.

    δA = 2 r₀ ℓ / 361             δB = −2 r₀ / 361
    δM = (r₀² ℓ − p₀²) / (361 p₀)
    δb = 2 h² r₀ (1 − ℓ) [1 − cos y + (C/S) sin y].

The first row of the eigenvector equation fixes z = −U/(t₀ M). The determinant is quadratic in t. The theorem `localBranch` continues each simple root with the exact quadratic formula, then inverts the C19 symbol locally. Differentiating F at fixed y and using the two row equations gives `waveSlope`,

    ∂ₛ kᵢ(0) = I(y) Gᵢ
    I(y) = [z² δb − t₀(δA − 2z δM + z² δB)]
           / [h² L′(k₀) (A − 2z M + z² B)].

All unsubscripted matrix entries in this last formula are evaluated at the control. The final factor in the denominator is 1 + (p₀ − r₀ z)² / 361. It is strictly positive. The bounds on z and the numerator are proved algebraically, with no fitted inputs or numerical evolution.

| Branch at k₀ | Proven amplitude ratio | I(y) | Phase speed nearer the source, relative to the farther site |
| --- | --- | --- | --- |
| Lower frequency, faster group | 0 < z < 0.1 | Negative | Increases at first order |
| Higher frequency, slower group | z < −40 | Positive | Decreases at first order |

To compare the same lateral separation throughout a passage, take i = (0,d+m,d−m) and j = (0,d+m+1,d−m−1) for each integer depth index d and m > 0. The actual depth label is 2d. The sites are C19 neighbors and Gᵢ > Gⱼ. For any nonempty finite set of indices, the derivative of the summed near-minus-far wavenumber is

    I(y) Σ_d (Gᵢ − Gⱼ).

The signs in the table therefore persist through every such sum (`splitStrip`, `twoModes`). A larger wavenumber means more phase per label at the same frequency. The slow branch has the phase delay expected for inward refraction. The fast branch has the reverse phase ordering. The strip samples prescribed positions. It neither propagates an energy packet nor measures an exit angle.

## Why the local calculation cannot settle bending

In the rotating variables of Metric's `rotate_force` and `relative`, the area interaction uses a phase on the link between two sites. The common χ rotation cancels. At update n the factor is

    Rᵢⱼ(n,s) = [conj(βᵢ(s)) βⱼ(s)]ⁿ.

A uniform background makes this one. With the populated point source, write q = h² r₀ (1 − ℓ) / S > 0. Lean proves for the very same neighbor pair

    Im ∂ₛ Rᵢⱼ(n,0) = n q (Gᵢ − Gⱼ).

This is strictly positive for n > 0. The theorems `bondFactor`, `relativeRate`, `sameScale` and `stripComparison` identify the factor and compare its derivative to the retained phase contrast. Both derivatives contain exactly the same spatial Green difference. Taking a weaker source or simply moving farther out cannot justify dropping this coefficient relative to the local contrast. Growth of the derivative in n does not imply growth of energy or of the finite-strength phase factor, which has unit magnitude in the allowed regime. These formulas apply at finite n. They do not interchange source and long-time limits.

**Decision.** A single local light speed cannot represent both forward modes. Freezing the coefficients also omits a first-order link term. The calculation establishes neither a net inward turn nor a net outward turn. The unresolved quantity is the signed, control-subtracted transverse energy response of the transmitted wave. It depends on branch selection, interference and the actual link forces. The existing [four-plane identity](PULSE_FLYBY.md) and [paired response](PULSE_ARM.md) keep those effects. A replacement by local speeds would require proving a transfer from those speeds to that observable with an error smaller than the retained turn. There is no basis here to claim Einstein's coefficient.

## Reuse and checks

Local working tree on LeanLensingDerivation 284352eb7b57443b422104886e9e9c8839aa8028. Imported the existing pinned proofs through [SpeedGap](LightDeflection/SpeedGap.lean), [PulseInteractions](LightDeflection/PulseInteractions.lean) and [ClockBend](LightDeflection/ClockBend.lean). The pinned revisions are LeanMetricDerivation baecb6ed73140d018e817291b609d29e85c48594, LeanGravityDerivation dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, LeanMaxwellDerivation 8ba1c40fa36fa88d01a8c658680f2f33d920c64f and C19Core 256162ba4119650411258c4776638458ad21a481. Discovery covered 24 local checkouts and the refreshed 21-repository public snapshot. Dark Energy's optical seed is an injection identity. Newton's matter calibration is independent. No new dependency or simulation.
