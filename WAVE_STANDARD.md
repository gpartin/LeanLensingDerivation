# What can serve as a clock and ruler on the lens background?

**Partial.** The point solution supplies a clock. With Metric’s outer characteristic as the ranging convention we can calculate the local ruler, including its weak response and far normalization. The fixed-step rotating background has a different long-wave response from the prepared vacuum. A nonzero operational reference speed for the lens experiment remains open.

These are analytic Lean results for Paper 45 v40.5. No simulated trajectories or assumed geodesics enter.

## What already existed

The search started at C19Core, followed C19FieldSectors and the dependency graph, then checked the other local derivations for compatible measurements. The six physics dependencies below are already in the [manifest](lake-manifest.json). No new library is needed.

| Source | What carries over |
| --- | --- |
| [C19Core](https://github.com/gpartin/C19Core/tree/256162ba4119650411258c4776638458ad21a481) | Complex Ψ and χ, action, centered step, infinite-site laws and C19 symbol. A clock and a detector require a state. |
| C19FieldSectors, local c099487 | The integration proof separates the populated clock, vacuum Maxwell and Dirac preparations. Its Stage2 import resolves to Gravity. Importing the wrapper again would duplicate dependencies. |
| [Gravity](https://github.com/gpartin/LeanGravityDerivation/blob/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d/LeanGravityDerivation/Stage2/PointSource.lean) | Direct reuse of point_histories, measured_point_response and continuum_point. These give the common clock at infinity and the derivative at a fixed physical separation. |
| [Metric](https://github.com/gpartin/LeanMetricDerivation/tree/baecb6ed73140d018e817291b609d29e85c48594/LeanMetric) | Optical.radar, the transverse determinant, rotations, amplitudes, wave_step, slow and the slope of a shifted carrier. Its outer-cone construction specifies a ranging mode and a scaling regime. |
| [Maxwell](https://github.com/gpartin/LeanMaxwellDerivation/tree/8ba1c40fa36fa88d01a8c658680f2f33d920c64f/LeanMaxwellDerivation) | The vacuum phase and flux calibration uses speed √12 in its units. The spatial mode and eigenvalue are reused through [OccupiedLaunch](LightDeflection/OccupiedLaunch.lean). The ambient lens has nonzero axial matter even at source strength zero. |
| Dirac ea8060a and Gauge f6de20b | Existing geometry, character and shared-action infrastructure. The free-fermion velocity and conserved matter current do not measure the transmitted light speed. |
| Lensing | [Point](LightDeflection/Point.lean), [Response](LightDeflection/Response.lean), [complete root count](LightDeflection/OccupiedCount.lean), [harmonic flux](LightDeflection/ModalFlux.lean) and [carrier energy](LightDeflection/CarrierEnergy.lean). The native reference is matched to the zero-source history by ambient. |

Other local candidates were checked by declaration and hypothesis. RedShift 510e1fc Stage 10 requires a supplied nonzero native speed. Lorentz 30e72d0, KleinGordon f9d90a5 and Schrodinger 00c785f address different free or limiting sectors. DarkEnergy a17b832 includes a different population and centered-step tests. DarkMatter 49269dc has regional clock and transport diagnostics. None supplied a verified return signal on this rotating background. The local Higgs checkout had no Lean source to reuse. Sibling checkouts outside the manifest are comparison evidence only.

## 1. What the clock and ruler say

Write d for the fractional clock dent on the point history and N = 1 − d for the local tick rate relative to infinity. Let I be the squared optical index from Response. In normalized coordinates, the specified outer speed v and squared local length factor B obey

    v² I = 1                  B = N² I.

Here B labels a distance conversion only. For a small uniform segment of coordinate length ℓ the local round-trip time is N·2ℓ/v. Half that time divided by ℓ, squared, gives B. The proof of [localRadar](LightDeflection/StandardFrame.lean) is conditional on the specified signal speed. [differentRulers](LightDeflection/StandardLimit.lean) shows why the same clock paired with two distinct positive speeds would give two different distance readings.

Let σ be physical source strength, a the refinement scale and r a fixed positive physical separation. With the existing native argument σ/a, differentiate at zero strength at each mesh before taking the limit. Put D = μ/r, with μ the existing clock normalization, and η the outer-index response defined in Response. The [pointScales](LightDeflection/StandardFrame.lean) limits are

    ∂σ N → −D           ∂σ B → 2(η−1)D           ∂σ v² → −2ηD.

These are the clock and the two conditional squared quantities. They use the same physical source map. The [far-field theorem](LightDeflection/StandardLimit.lean) gives N, B and v² tending to one on that convention. One here is a normalization. It does not measure the absolute speed or demonstrate a returning pulse. This argument does not assert that a fixed nonzero σ remains admissible at every mesh.

## 2. Does the native wave supply that standard?

The point history rotates even without the source. The fixed time update is h = 1/19. The principal-characteristic construction in Metric’s OpticalBridge.realized uses a shrinking step T·e, where both factors tend to zero. [distinctScaling](LightDeflection/StandardLimit.lean) excludes identifying that step with h throughout refinement. For the native background we used the following independent checks.

1. **Laboratory phase.** For every transverse root z of the original quartic with spatial symbol 0 < L ≤ 96, Z = αz is the laboratory χ time multiplier, with α the ambient χ rotation. [labGap and labStep](LightDeflection/SignalGap.lean) give |Z| = 1 and |Z−1|² > 55/361. The raw laboratory phase cannot approach zero modulo a full turn. A carrier can rotate in place.
2. **Phase slope.** Metric’s slow and the earlier zeroSlope handle a relative phase starting at zero. [allSlopes and diagonalSlope](LightDeflection/SignalSlope.lean) allow any starting phase. If a differentiable real phase branch solves the transverse determinant for small positive spatial phase increments k along the launch diagonal, its derivative at k = 0 is zero. At a double row zero the proof shifts both phase origins and reuses slow. At a single zero the other row is nonzero and differentiation fixes the slope. No existence of smooth branches is assumed as a conclusion.
3. **Energy transfer.** [allPlanes](LightDeflection/SignalPlane.lean) realizes every root along that diagonal for 0 < k < π on the homogeneous coupled tangent update at all layers and sites. Both amplitudes are nonzero. For middle χ amplitude u, neighbor phase ratio q and the Stage 14v χ energy E, [timeFloor and bondRate](LightDeflection/SignalRate.lean) give

       E ≥ 25 |u|²             |link current / E| ≤ (4/25) |Im q|.

   The time-difference term alone bounds the denominator. The numerator uses the existing harmonic flux and bond weights. [planeEnergy, planeRate and noPositiveRate](LightDeflection/SignalPlane.lean) show positive energy and zero limiting normalized current for any fixed linear projection as k tends to zero, even if the selected root changes with refinement. A convergent finite multiplier converting site and tick units cannot turn that rate into a positive limit.

## 3. Interpretation

This eliminates a specific shortcut. Neither the differentiable phase slope at zero nor isolated transverse χ current per unit χ energy in this limit supplies a positive reference speed. The unit outer speed is conditional on a different measurement hypothesis. The result does not say that light stops. It leaves open a modulated signal with a finite carrier, interference, energy in other components, and the nonlinear pulse. No conclusion about the sign or size of the final deflection follows.

The missing evidence is a source-free signal on the same populated history whose round-trip delay, energy transport and clock/ruler conversion agree under the physical scaling used by the incident signal. The existing π/3 carrier has nonzero single-mode currents at fixed native pitch. A fixed native pitch is not a fixed physical wavelength under refinement. Establish the signal and scaling together before using the resulting speed in K. A proof that the proposed signal fails is different from a no-go theorem for every C19 observable.
