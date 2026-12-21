# Which wave does the Maxwell launch excite?

**The earlier pulse-speed proof times the higher rotating-frame frequency. The other forward mode has the larger calibrated χ signal at launch.** The difference survives the first update. Both persist for the uniform linear comparison with the same initial data. Choosing the first speed as the speed of the entire transmitted pulse would still be premature.

This is an analytic check of the reference signal on the populated background, using Paper 45 v40.5 (FlatV37) at the native step 1/19 and diagonal pitch π/3. No simulation, coefficient fit or ray path is used.

## Three measurements that should stay separate

| Measurement | Result | Scope |
|---|---|---|
| Spatial projection of the actual two-site launch at pitch π/3 | Lower-mode χ amplitude exceeds ten times the higher-mode amplitude on layer pairs (0,1) and (1,2). | Exact for any source parameter. This combines sites across the wave. |
| First local reading on layers (1,2) | Each of the seven advancing neighbors receives positive transverse carrier energy. The lower-mode filter reads over 160 times the higher-mode filter, which also reads above zero. | For sufficiently small source strength around zero. A local two-sample filter on a broadband signal cannot separate spatial frequencies. The ratio is an amplitude ratio, independent of the energy positivity test. |
| Forward pair reconstructed from the spatial projection in a uniform linear background | The lower mode's separate χ current exceeds 36 times the higher mode's. Even including interference, their combined current is positive at every update on both upstream bond depths. | Fixed spatial harmonic. Excludes the other two roots, the remaining spatial frequencies and subsequent nonlinear transfer. |

## Reuse and normalization

[LaunchTransfer](LightDeflection/LaunchTransfer.lean) imports the pinned Maxwell radiation proof for the incident wave and reuses the [occupied modes](OCCUPIED_MODES.md), [launch scores](LightDeflection/LaunchScores.lean), and [pulse timing](PULSE_SPEED.md). The incident wave is cut down to two sites and placed in a populated medium. That changes the evolution problem. The previous peak-speed proof prepares a mixed χ–Ψ wave instead.

For the two forward roots write the rotating time factor as z = exp(−iy). Low and high refer to y below and above π/2. They do not order the envelope speeds. The spatial symbol at the carrier is 22. Use the determinant, shifts and coefficients from [PulseBranch](LightDeflection/PulseBranch.lean). Set t = 22/361. With α, β the background rotations, a, b their respective shifts, and A, B, M the χ, Ψ and mixing coefficients, the two equations for a mode of unit χ amplitude are

```
(a − tA) + tM r = 0
(b − tB) r + tM = 0
r = −(a − tA)/(tM)
J = Im(αz) + r² Im(βz)
```

Here r is the accompanying Ψ amplitude. [BranchWeights](LightDeflection/BranchWeights.lean) gives r < −40 and J < −320 on the high root, while 0 < r < 1/4 and −2 < J < 0 on the low root. A large Ψ component on the high branch makes raw scores on the two branches hard to compare.

For two consecutive rotating-frame pairs (p,q) and (u,v), [ModeReadout](LightDeflection/ModeReadout.lean) uses

```
R = [αz u − conj(α) p + r (βz v − conj(β) q)] / (2i J).
```

The normalization makes a pure matching wave return its current χ amplitude and rejects a distinct temporal root at the same pitch. Removing the phase zⁿ from R gives the complex amplitude at sample n. These properties explain what the detector can establish when the input contains many wavelengths.

## Why persistence needs phase

The finite projected χ field X obeys the exact recurrence

```
X(n+2) = (2 − 22h²) X(n+1) − X(n) + h² F(n+1).
```

Here F is the spatial projection of the on-site and χ–Ψ forcing left after extracting the direct χ spring. With the launch phase factor λ and h = 1/19, the first three X values are 2λ, 2 and 2 conj(λ). The projected transverse Ψ value is still zero on the third layer. The first change of the phase-corrected score multiplies it by conj(α z λ), a unit complex number.

On the high branch the **change** is larger than the entire starting score even though its magnitude is preserved. Think of the tip of a clock hand. It can move farther than the length of the hand without any change in length. Thus summing sizes of individual corrections from launch already fails the small-error test. The [signed calculation](LightDeflection/SignedPersistence.lean) instead keeps their directions. Under summability of the later drive it applies the existing [persistence theorem](LightDeflection/ModalDrive.lean). The limiting score vanishes exactly when the later sum cancels the rotated score. Summability and noncancellation for the full nonlinear spatial projection remain unproved.

The homogeneous comparison has zero drive at every step by construction and satisfies both tests of convergence and noncancellation. [ForwardControl](LightDeflection/ForwardControl.lean) uses the existing [two-mode current](FORWARD_PAIR.md) including the interference term. With amplitudes u (high) and v (low), |v| > 10|u|. The low mode's forward factor exceeds 0.36 while the high mode's is at most 1. Squaring the amplitudes gives the factor 36. The cross term, after removing the common positive bond factor, costs at most 2|u||v|, less than 0.2|v|². The low contribution alone covers that cost.

## What a detector can decide

[ReceiverTest](LightDeflection/ReceiverTest.lean) starts a separate record at each advancing neighbor. On the first pair it sees zero transverse fields followed by nonzero χ and zero transverse Ψ. The filter magnitude therefore reduces to |u|/(2|J|). In this special case the 160-fold gap follows from the filter weights alone. It cannot identify the fraction of energy in either mode. The local residual includes spatial transport as well as deviations from linear evolution.

At any later sample, a reversal of this local ordering requires the sum of the magnitudes of the two accumulated, phase-sensitive corrections to exceed 159 times the initial high reading. If both local fields eventually return to zero, the corrections cancel each initial reading exactly in the limit (`passage`). A lasting local signal is therefore the wrong requirement for a passing pulse.

The downstream χ current and its relation to the complete pulse remain open.
