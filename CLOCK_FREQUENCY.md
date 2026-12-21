# Which frequency would a stationary χ clock measure?

[ClockFrequency.lean](Checks/ClockFrequency.lean) uses the launch, native time step 1/19 and the original populated reference. It separates three different experiments.

| Signal | Timing | Cycles per χ-clock time unit |
| --- | --- | --- |
| Actual prepared Maxwell pair, either site | Clock on that site over the prepared step | 0.74 to 0.76 |
| Uniform Maxwell-connected tangent wave at pitch π/3 | Undisturbed populated reference clock | 1.75 to 1.87 |
| Other uniform forward tangent wave at the same pitch | Same reference clock | 5.3 to 6 |

Every endpoint in the table is a strict bound from `intervals`. The last two rows compare possible steady patterns. They do not say that a particular incoming crest changed from the first frequency to either of the others.

## Branch identification

[BranchID](LightDeflection/BranchID.lean) varies uniform field strengths along a fixed path from vacuum to the populated reference. Its low branch starts with the Maxwell phase and a transverse χ perturbation. The other starts as a pure Ψ perturbation. The parameter along this path is independent of elapsed time. The theorem `unique` proves that **any** continuous solution in the principal positive-frequency interval starting with the Maxwell phase follows the low branch on this path. Switching labels would require a root at π/2, where the determinant stays strictly negative. Theorem `identified` ties this to the existing radiation, speed and ray results.

## Operational frequency

At a stationary site take the complex transverse χ component used by the light detector. Divide each new nonzero sample by the preceding nonzero sample. Count decreasing phase as positive. Use the principal phase step, in radians, and divide the accumulated phase by 2π times the time on the local χ clock. This is a phase measurement. It cannot count extra whole cycles between samples, and a gap with zero amplitude has no defined phase.

* The prepared pair advances by arccos(350/361) over 1/19 clock units. Theorem `launch` checks this on the actual two launch sites.
* In the uniform populated comparison the laboratory multiplier is α exp(−iy). The observed phase advance is y − arccos(Re α) for the two forward roots. Theorems `uniform` and `populatedReadings` apply this to the existing tangent solutions. The undisturbed clock advances by (1/19)(15.130466/19) per update, as checked by `referenceTime` before arrival.
* For the finite pulse, `actual` substitutes the original coupled force into the phase ratio and includes the changing clock throughout any valid measurement window. If u is the current sample, v the preceding sample and D the native scaled drive, the next-to-current ratio is 2 + (D − v)/u. The denominator includes the difference of both endpoint clock corrections. This formula is not a claim of a constant received tone.

These are model units. To convert to hertz, divide by the independently calibrated seconds per model clock unit. No such conversion is assumed. In particular, the calculation cannot label a branch visible light or microwave radiation.

## Consequence for bending

The result `spectralFloor` applies to all four temporal roots, in both propagation directions, for spatial symbol 0 < L ≤ 96. Each single populated tangent mode has absolute frequency above 1.47 on the reference clock. Its phase step also exceeds the vacuum launch step in magnitude. Theorem `noMatch` therefore excludes transmission as a single uniform mode with unchanged launch phase at any diagonal pitch strictly between 0 and π. This is not a proof of total reflection. The finite launch has multiple frequencies and can excite several modes. [PairScope](LightDeflection/PairScope.lean) already rules out representing both fields throughout the launch by just four fixed tones each.

Theorem `byClock` identifies the Maxwell-connected root from its frequency interval alone among the two positive roots at this pitch. Its isolated ray coefficient is negative. [BeamChannels](BEAM_CHANNELS.md) also rules out 4 for the fixed forward-current mixture without interference. Neither conclusion determines the outgoing direction of the complete pulse. The full-pulse response depends on a signed estimate of the changing direct and interference contributions at late times on the same four receivers, with positive escaping flux. The profile-normalized full coefficient remains open.

This standalone check imports the local BeamChannels check. It adds no dependency.
