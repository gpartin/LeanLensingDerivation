# Which forward wave sets the received peak?

**The lower rotating-frame frequency has the faster envelope.** At diagonal pitch π/3 the two speeds differ by more than a factor of two. The lower mode also dominates two comparisons of the whole limiting envelopes when their amplitudes are fixed by the Maxwell launch. A separate question remains for the original finite, nonlinear launch. We need a bound on everything it sends to the receiver besides these two envelopes.

This uses Paper 45 v40.5 / FlatV37 at the native step h = 1/19. The diagnostics below use diagonal depth and update count. Physical calibration with the wave-built clock and ruler remains open.

## 1. Speed from the coupled equations

The [earlier speed proof](PULSE_SPEED.md) selected one of the two forward roots. The [launch analysis](MAXWELL_PERSISTENCE.md) showed that the other has the larger calibrated χ amplitude. Keep the same populated reference, carrier, stencil symbol L and temporal phase factor exp(−iy). Low means 0 < y < π/2. High means π/2 < y < π with both diagonal factors positive. The labels refer to the rotating frame.

For spatial pitch k, set t = h² L(k), with t₀ = 22h² at k₀ = π/3. Write α and β for the χ and Ψ background rotations, p and ρ for the reference Ψ and χ amplitudes, and a, b for the two shifts.

```
L(k) = 32(1 − cos k) + 4(1 − cos 2k)
a(y) = 2 [Re α − Re(α exp(−iy))]
b(y) = 2 [Re β − Re(β exp(−iy))]
A = 1 + p²/361      B = ρ²/361      M = pρ/361
D = (a − tA)(b − tB) − (tM)² = 0
P = aB + bA         Δ = P² − 4Bab
```

Since AB − M² = B, the determinant is quadratic in t. [LowSheet](LightDeflection/LowSheet.lean) proves that **the plus sign** in (P ± √Δ)/(2B) returns t₀ on the low branch. The high branch uses the minus sign. Keeping the old sign would follow a different solution. Locally invert the stencil with k = arccos(√(9 − t/(8h²)) − 2).

With χ normalized to one, r is the accompanying signed Ψ amplitude. Projecting the derivative of D onto that mode gives

```
r = −(a − t₀A)/(t₀M)
S = A − 2Mr + Br² = 1 + (p − ρr)²/361
J = Im(α exp(−iy)) + r² Im(β exp(−iy))
v = 1 / k′(y) = h² [32 sin k₀ + 8 sin(2k₀)] S / (−2J)
```

[GroupVelocity](LightDeflection/GroupVelocity.lean) proves this expression for both roots. Both have J < 0. [SpeedGap](LightDeflection/SpeedGap.lean) and [MatchedWidth](LightDeflection/MatchedWidth.lean) give rigorous bounds, without numerically solving for a root.

| Mode | Depth per update |
|---|---|
| Low | 0.086 < v < 0.200 |
| High | 0.029 < v < 0.042 |

Thus 2 < v_low / v_high < 7. These are bounds on the moving peak of a narrow band, distinct from the speed of first contact along a lattice edge.

## 2. Detecting a moving wave

[LowTrain](LightDeflection/LowTrain.lean) applies the earlier occupied plane-wave construction, superposition and finite sums with the low pitch map. [LowerArrival](LightDeflection/LowerArrival.lean) uses the existing finite-aperture, weak-probe and far-source results. For rescaled depth Z and time T the normalized χ envelope is

    |sinc((k′(y) Z − T)/2)|,    sinc(u) = sin(u)/u,    sinc(0) = 1.

A finite schedule containing the predicted peak selects it strictly above every other sampled time in the prescribed limits. The two-receiver depth difference divided by the peak-time difference tends to v. The limits retain their order. First the source recedes on fixed records, then the probe weakens, the band narrows and finally the number of tones increases.

## 3. Follow the entire limiting pulse

A fast wave can appear brighter while spending less time at the detector. To check that effect, integrate from T = 0 to infinity at each Z ≥ 0, including all sidelobes. Fix the two amplitudes using the projected Maxwell launch at the carrier. The [first calculation](MAXWELL_PERSISTENCE.md) distinguishes this spatial projection from the 160-fold ratio of the local filters.

We compare squared transverse χ amplitude and, separately, each carrier's harmonic χ current multiplied by its squared envelope. The latter is a comparison of individual current contributions on each of the two upstream bond depths. It excludes cross terms and is not an integral of the full nonlinear current.

| Preparation | Integrated squared χ amplitude, low / high | Envelope-weighted separate χ current, low / high |
|---|---:|---:|
| Equal temporal bandwidth | > 50 | > 18 |
| Equal initial spatial width | > 14 | > 5 |

[EnvelopeMass](LightDeflection/EnvelopeMass.lean) proves that the squared profile is bounded by 5/(1 + u²), has positive finite area and is even. With equal temporal bandwidth the shapes have different arrival times. At least half of each profile lies at T ≥ 0, so the launch amplitude ratio above 10 and separate current ratio above 36 imply the first row. See [WholePulse](LightDeflection/WholePulse.lean).

For equal initial spatial width, rescale each envelope to |sinc((Z − vT)/2)|. At time zero their shapes coincide. Integrating either squared envelope now gives exactly the same captured area divided by its own speed. The low mode has less time at the receiver, but the speed ratio is below seven. Thus the intensity ratio exceeds 100/7 and the separate current ratio exceeds 36/7. See [MatchedWidth](LightDeflection/MatchedWidth.lean).

These integrals concern the **limiting** envelopes. No interchange of the infinite observation time with the weak-probe, narrow-band or distant-source limits is assumed. The two preparations test sensitivity to bandwidth. Neither preparation has been identified with the full spectrum of the two-site launch.

## 4. Can interference change the winning peak?

[PeakLoc](LightDeflection/PeakLoc.lean) allows arbitrary relative phases in the equal-width comparison. Let A₀ be the low peak amplitude. The high contribution is everywhere smaller than A₀/10. Even if a further waveform contributes up to A₀/10 in magnitude at every time, the combined magnitude stays within A₀/5 of the low envelope.

At the predicted low arrival the receiver sees at least 0.8 A₀. Outside |Z − v_low T| < 4, the low envelope is at most 0.5 A₀, so the combined magnitude is at most 0.7 A₀. Every time that matches or beats the predicted reading therefore lies in this fixed window. The number 4 here is a convenient bound in rescaled envelope coordinates, unrelated to gravitational deflection.

The maximum exists for a continuous record. As the depth grows, dividing depth by any such peak time gives a speed tending to v_low. This conclusion uses the combined magnitude and includes interference. For the ideal forward pair the additional waveform is zero. The ten-percent allowance is a sufficient error bound. The actual residual still needs to be bounded.

## Open test

The complete two-site signal and a physical far-field propagation speed remain unresolved. The leading deflection coefficient is open.
