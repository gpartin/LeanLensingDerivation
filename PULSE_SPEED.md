# A moving signal in the populated exterior

**Result.** A specified mixed transverse χ–Ψ pulse has a reproducible positive peak speed on the zero-source rotating background. Finite records of the same signal are recovered arbitrarily far from a weak point source. This is a weak-probe, narrow-band result with fixed native carrier pitch. It gives a candidate signal for the measurement. Matching the optical experiment and the internal distance and time units remains open.

## What moves

Superpose waves with nearly the same frequency. They reinforce one another at one location and mostly cancel away from it. A receiver can take the magnitude of χ component 0 and ignore the rapid phase of the carrier. As the relative phases change, the region of reinforcement travels. This test measures a peak with finite normalized height, independently of the first nonzero disturbance at the edge of the lattice cone. The signal has tails. A moving maximum alone cannot establish an information speed for a message switched on at the source.

The preparation is explicit. Both fields start with transverse data on two layers. They keep their populated axial components, then evolve freely. The protocol selects one of the previously derived four temporal roots. It does not assume what fraction of the earlier spliced Maxwell beam excites that root.

## Native calculation

We reuse [the occupied modes](OCCUPIED_MODES.md), the [reference audit](WAVE_STANDARD.md), and the [vacuum and timing checks](SHORTCUT_AUDIT.md). The action is Paper 45 v40.5, with native centered step h = 1/19. The population, χ radius and complex rotations α, β are the same ones matched to Gravity’s zero-source history by `Modes.ambient`. The argument uses no simulation, imported ray law or fit.

For depth D = i₁ + i₂ along the launch diagonal take spatial phase kD and rotating-frame time phase −yn. The relevant formulas are

```
L(k) = 32(1 − cos k) + 4(1 − cos 2k)
t = h² L(k)                k₀ = π/3                 L(k₀) = 22
A = 1 + p²/361             B = r²/361               M = pr/361
a(y) = shift(α,−y)         b(y) = shift(β,−y)
shift(c,x) = 2 [Re(c)(1 − cos x) + Im(c) sin x]
(a − tA)(b − tB) − (tM)² = 0
```

Here r and p are the ambient χ and Ψ magnitudes. A and B label matrix entries. Select π/2 < y₀ < π with both diagonal factors positive at k₀. [PulseBranch](LightDeflection/PulseBranch.lean) proves existence, and [PulseArrival](LightDeflection/PulseArrival.lean) proves uniqueness in this interval with these signs. Since AB − M² = B, the selected local inverse is

```
P = aB + bA
t(y) = [P − √(P² − 4Bab)] / (2B)
k(y) = arccos(√(9 − t(y)/(8h²)) − 2)
d = k′(y₀) > 0               v = 1/d > 0.
```

The determinant remains zero nearby. As y increases both shifts increase, so a nonpositive k′ would force a strictly increasing determinant there. The inverse slope d measures updates per unit of diagonal depth. The reciprocal v measures depth units per update. Neither is an SI speed or a radar length. The full update keeps h fixed.

## From waves to a pulse

[PulseTones](LightDeflection/PulseTones.lean) uses `Modes.planeExists` with the C19 spatial eigenfunction, normalizes the χ coefficient, and proves superposition for the coupled tangent step. Use m frequencies y₀ + εℓ/m for ℓ = 0,…,m−1, with equal χ weights 1/m. Both fields have their required mode amplitudes. Let Z = εD and T = εn be the scaled depth and scaled update count. At fixed m, after removing the unit carrier phase, the limit as ε tends to zero is

```
(1/m) Σ exp[i (dZ − T) ℓ/m].
```

[PulsePeak](LightDeflection/PulsePeak.lean) sums this geometric series. As m increases the magnitude approaches

```
H(Z,T) = |sinc((dZ − T)/2)|,          sinc(x) = sin(x)/x,     sinc(0) = 1.
```

The peak equals one exactly at Z = vT. Elsewhere the magnitude is strictly smaller and bounded above by 2/|dZ − T|. This gives a localized longitudinal envelope in the limit. Finite frequency sums can have repeat peaks outside a selected window. The construction truncates the launch on a finite patch, with a transverse aperture wide enough for the chosen receiver records. There is no claim of a permanently confined three-dimensional pulse.

## What real finite updates establish

1. [PulseNative](LightDeflection/PulseNative.lean) differentiates the exact centered evolution on the populated control with respect to the small launch amplitude s. It uses the existing regularity, locality and finite footprint results. `shotLinear` identifies the transverse first variation at every fixed layer. `inside` shows the aperture boundary cannot affect any sample whose backward cone is covered. The launch is free after the two initial layers.
2. [PulseFar](LightDeflection/PulseFar.lean) places the experiment at an arbitrary offset from Gravity’s point source. Kernel decay and the off-source lattice equation give the limiting radius and population. Continuity of the full nonlinear update transfers this to each finite record. The weak-source regime for a physical background is the one supplied by Gravity’s `point_histories`.
3. [PulseArrival](LightDeflection/PulseArrival.lean) compares sampled magnitudes. Given a finite schedule including the predicted time dZ, that reading exceeds every other scheduled reading once the scale conditions hold. The sampling uses integer floors. The aperture can be enlarged to cover both receivers at once. For any two distinct ordered nonnegative depths the ratio of depth difference to the difference of those sampled peak times tends to v. The peak is characterized analytically before constructing a schedule. This comparison does not establish global maximization over every native tick outside the schedule.
4. [PulsePowerCheck](LightDeflection/PulsePowerCheck.lean) includes the time difference and all 18 weighted neighbor links from the existing `Carrier.energy`. Normalizing by s² gives a positive constant times H². The peak therefore persists in the local transverse χ energy diagnostic. Total coupled energy, energy flux divided by density, and the final direction of escaping radiation are separate observables.

**Order matters.** For a requested tolerance first choose sufficiently many frequencies, then sufficiently small spacing ε, then a sufficiently weak nonzero launch, then move the finite experiment sufficiently far from the source. Equivalently, take the far-source limit for fixed finite records first, then the weak-probe limit, then the envelope scaling and finally the large frequency count. The source strength and probe amplitude are separate parameters. This argument supplies no uniform estimate for an arbitrary simultaneous limit or for a whole encounter at fixed impact.

## Limitations

This identifies a measurable candidate and removes the need to guess its speed. The central carrier pitch stays π/3 as the envelope is widened. This differs from the earlier vanishing-pitch limit, and also from a stipulated fixed physical carrier wavelength under refinement. The open check is whether the actual incident Maxwell preparation and the ranging protocol select this same signal with the required physical scaling, including the return measurement. Neither a radar round trip nor a universal speed for other branches has been proved here. There is no new value for K, L or the deflection coefficient.
