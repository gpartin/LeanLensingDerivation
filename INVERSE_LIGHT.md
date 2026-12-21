# Inverting the four-receiver measurement

[Lean source](Checks/InverseLight.lean) · [Clock calibration](Checks/RadarMatch.lean) · [Field history](Checks/LateSettle.lean)

**Open result.** The exact inverse condition is proved. Whether the populated Maxwell history satisfies it over the entire encounter remains undecided. The number four below is the requested target. It has not been derived as a prediction.

## What the fourth receiver must see

Use the fixed lattice, the original tandem preparation and the four planes a, c, d, e. For a measurable record ending at update N let E be the signed control flux, M the source derivative of the transverse moment and X = M/E on each plane. The derivative is taken at zero source strength. The clock response g is the positive C19 Green kernel at the matched clock divided by χref. RadarMatch and ObserverAudit supply the exact small-source limit of the angle divided by the fractional clock deficit. This is a definition of a leading coefficient, with no finite-strength truncation or single-mode hypothesis.

    incoming = (X_c − X_a) / (c − a)
    M_required = E_e [ X_d + (e − d)(incoming − 4g) ]
    measured coefficient − 4 = (M_required − M_e) / [ E_e (e − d) g ]

The denominator is positive on a measurable record. The positions in these differences are plane labels. Equal transverse and longitudinal scales follow from the reciprocal timing calculation, not an identification of individual lattice sites with physical lengths.

Theorem nativeInverse solves for the interference contribution at e. It must equal M_required minus the direct contribution at e. The other three readings already include their own interference. Each M equals the final storage response plus N times the antisymmetric bond response minus the time-weighted force contrast. These follow from LateSettle.decomposition and BeamChannels.receiver on the same trajectory. Theorem necessary bounds how much the cross terms can change the result.

## What can be varied

* **Pitch.** The squared changes in time and space are 22/361 and 3. Together they pick π/3 uniquely on [0, π] for the original diagonal input. Changing the pitch changes the preparation. This does not select a universal frequency of light.
* **Population.** With the specified zero-source radius and rotation load, the free radial equation fixes the population at pop0². Other backgrounds require their own solutions.
* **Phase and polarization.** The transverse Ψ component vanishes at the first advancing site and is nonzero at the next. Theorem allowed ties its complex value at the second site to the surrounding χ and Ψ fields. In the source-free control the aligned Ψ/χ ratio there is −radius0 pop0/(361 + pop0²). A constant polarization fails even allowing nonzero frame rotations. These are field amplitudes, not outgoing energy shares.
* **Returns and interference.** Theorem uniquePath proves that the two full initial layers and free evolution determine every later component. The interference cannot be set independently while retaining those inputs.

## Scope of the result

Theorem nativeFour is an equivalence for a family of aligned flights. At each impact the receiver record must eventually be measurable. For every positive tolerance the absolute moment mismatch must become smaller than that tolerance times E_e (e − d) g. The small-source comparison is innermost, followed by long recording time, then the outer family. No intermediate time limit is assumed. A physical far-field application must supply receding source and receiver geometry. No universal impact family is built into the theorem.

The separate theorem four_iff preserves the older refinement experiment conditional on its intermediate limits. RefinedFlight documents why it does not hold a fixed physical waveform. Neither result identifies the measured clock amplitude independently with GM/c².

Local working tree based on 284352eb7b57443b422104886e9e9c8839aa8028. Reuses Dynamic.forced, PulseEntry.entry, RefinedFlight.locked, PitchScan.fixedPopulation, BeamChannels.receiver, LateSettle.decomposition and RadarMatch.eventClock. EmptyFar supplies only positivity of the same Green kernel. Discovery used local checkouts and the cached public index. No dependency changes or simulations.
