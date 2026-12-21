# How much of the Maxwell signal reaches the far receivers?

20 December 2026 · Paper 45 v40.5 · V3.7 · [Lean module](LightDeflection/ChannelPassage.lean) · [Populated preparation](POPULATED_FLIGHT.md)

**The signed current in a detector tuned to the Maxwell-connected frequency can approach the entire incoming transverse χ current over a matched finite observation.** The bound applies to the sum over every update in the chosen windows. It gives neither a fraction of the original energy escaping to infinity nor the sign of the deflection.

## What the bound says

Let η be any positive tolerance. Choose a finite set of lateral positions and two or more stations. Set each observation window to start the same amount of time before the predicted peak there. Use the same launch for all measurements. The [four-station theorem](LightDeflection/ChannelPassage.lean#L497) proves

    1 − η < downstream filtered net current / upstream unfiltered net current < 1 + η.

Both currents are positive. The absolute net current in the remainder and the absolute difference between the total and passed downstream currents are each less than η times the upstream unfiltered current. The latter bound retains interference. [Good and fraction](LightDeflection/ChannelPassage.lean#L193) also compare the two filtered readings.

For example, choosing η = 0.01 gives a ratio between 0.99 and 1.01 under the theorem's limiting conditions. The theorem gives no numerical threshold for source strength or amplitude. The ratio can exceed one because it compares signed detector readings, and energy can be exchanged with other parts of the fields. It is not a survival probability.

## What is counted

1. [BranchID](BRANCH_ID.md) identifies the lower rotating root at pitch π/3 by its continuation to vacuum Maxwell light. Let w and v be the complex one-update factors of this root and the other forward root in the populated control.
2. With two consecutive transverse χ readings X and Y, the passed signal is (Y − vX)/(w − v). [select and reconstruct](LightDeflection/ChannelPassage.lean#L29) recover the Maxwell amplitude exactly if X = x + u and Y = wx + vu. With a general field, the receiver is a two-sample filter. Other frequencies can contribute. It is not a complete spectral projection of χ and Ψ.
3. The C19 carrier link current is evaluated on the raw, filtered and residual traces separately. [forward](LightDeflection/ChannelPassage.lean#L88) fixes the orientation with the existing harmonic identity. [allTimes](LightDeflection/ChannelPassage.lean#L293) counts every signed crossing in the window. A return reduces the reading. Pairing the halves keeps a strict positive comparison even where the envelope has zeros.
4. [allUpdates](LightDeflection/ChannelPassage.lean#L228) uses compactness in scaled time. [transmission](LightDeflection/ChannelPassage.lean#L321) transfers the bound to the finite masked nonlinear evolution and a nearby point source. [across](LightDeflection/ChannelPassage.lean#L397) sums any fixed nonempty finite row of lateral positions. The four-screen implementation uses the diagonal link 14, with depth change −2 and no lateral change. This samples a row of links on each screen. A whole plane contains additional links.
5. [turnRate](LightDeflection/ChannelPassage.lean#L485) differentiates the actual filtered readings using both fields in the native evolution. Each center is the current-weighted lateral moment divided by its own net current. Each direction is the arctangent of a center difference divided by the screen separation. Subtract outgoing from incoming, then subtract the matched zero-source result. For positive impact and ordered, separated screens on opposite sides of the source, the weak turn is inward if the incoming angular response exceeds the outgoing one. The theorem computes that difference but does not establish its sign.

## Quantifiers and the remaining test

Choose a positive finite tone count, fixed scaled depths, fixed finite lateral sampling, a window of scaled duration 2H with H > 0 and exp(iH) ≠ 1, and a tolerance. In the four-screen geometry use z = 2, 4, 8, 10 and the populated path at depth −6j with positive lateral impact. The common lead time δ must allow nonnegative starts. To straddle each peak choose 0 < δ < min(arrival(2), 2H). The result holds for sufficiently large refinement j, then sufficiently small nonzero pulse amplitude, then sufficiently small source strength including zero. The mask covers all required backward cones. No simulation was used.

This order allows the source neighborhood to shrink with observation length and refinement. A pulse train can already have tails at the detectors. The estimate compares matched windows shifted by travel time and does not bound returns outside them. To infer an escaped fraction requires controlling the initially present signal, omitted links, other frequencies and late returns for the same preparation. To determine the sign requires resolving the difference of the lateral moments to first order in the source strength. A small error in total current, even one tending to zero, cannot decide that derivative.

## Reuse

The working lensing tree at 284352eb7b57443b422104886e9e9c8839aa8028 supplies PopulatedFlight, LowTrain, PulseSpeed, BranchID, Modes.oriented and OpticalReflection.linkSlope, with its existing upstream pins. The 24-checkout local scan and 21-repository public refresh also checked MaxwellPackets.lightBand, LeanLorentz.native_packet_history_step, the three-sector theorem, the periodic Dirac flux and the conditional metric ray result. Their vacuum, periodic, separate-history or ray assumptions do not give this coupled scattering measurement. No dependencies or historical launches were changed.
