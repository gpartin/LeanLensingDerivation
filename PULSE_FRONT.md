# A bright near side can give an outward slope at the front

[PulseFront.lean](LightDeflection/PulseFront.lean) gives the calculation for the two-site Maxwell launch into the populated history. No simulation or assumption about ray motion is used.

**Result.** At the third layer, the normalized center of one complete carrier detector moves toward the source and its immediate neighbor stays on axis. The line from the first center to the second therefore points outward. Both forward readings are positive. The entire effect comes from the last recorded energy on crossing bonds. These two planes sample the front. Their slope cannot decide the direction of the escaping pulse.

## The measurement

The state at a lattice site consists of the complex χ and Ψ fields. An observer compares the transverse χ carrier on two planes, weighting each crossing by its lateral position and dividing by that plane's forward reading. The calculation uses the two prescribed starting layers and the subsequent coupled v40.5 updates. The integer depth labels count lattice layers. The internal observer's distance and time standards still have to be used to interpret a physical angle.

Let j be the launch tip, N ≥ 1 the number of recorded updates, and D = depth(j) + 2N. A C19 bond advances by at most two depth units. By the [causal support bound](LightDeflection/FlightCone.lean), the transverse carrier at a site beyond D is zero through layer N+1. The energy assigned to a crossing bond can nevertheless be nonzero.

For any plane beyond D, let i be a site on the far side and l its neighbor on the launch side. Write q for the transverse amplitude and w for the C19 weight. The sum of [recorded transfers](LightDeflection/CarrierEnergy.lean) through that bond is exactly

    w |q(N+1,l)|² / 4.

Every earlier term cancels or vanishes. This is the boundary term in the energy accounting. It does not imply that a wave has propagated to i. The result holds for every source strength. At D+1 and D+2, [nonzero leading amplitude](LightDeflection/TipDominance.lean) makes the control normalization strictly positive for every N. At D+2 the active crossings are centered, so the measured lateral displacement is exactly zero.

## Why the two signs differ

Take N = 2 and any positive lateral launch offset. The planes are at depth(j)+5 and depth(j)+6. `signedMoment` pairs the entire first plane with its reflection. Each bond's contribution to the first derivative is the lateral offset times its weight times the near-minus-reflected intensity derivative, divided by eight. The [path comparison](LightDeflection/PathOrder.lean) makes every paired contribution nonpositive, with one strictly negative. The proof uses all crossings and their actual normalization.

For every sufficiently small positive source strength at this fixed launch, both denominators stay positive, the first center is strictly negative, and the second is zero. The positive lateral axis points outward. This proves both a strictly positive derivative of the two-plane angle and an actual outward secant for small positive source. It does not establish outward scattering. The [time decomposition](PULSE_TAIL.md) has exactly zero interior contribution on these two planes at any recording length and for every partial cutoff.

## Consequence for the full encounter

For the same launch, an interior sum ending at update K vanishes at any plane beyond depth(j)+2K, even when the final recording is longer. On a matched four-plane sample, a nonzero partial turn therefore requires

    2K ≥ depth(first incoming plane) − depth(j).

Once the first plane lies beyond that range, the late and endpoint bound must cover the entire measured turn. A fixed early window cannot certify a positive margin along a family with an increasing launch-to-first-plane gap. This does not prevent early changes from influencing the later wave.

The unresolved sign is that of the interior transfer after arrival, with control of the final terms, positive escaping normalization, and stability under moving the cuts and extending the recording. No value of the asymptotic deflection coefficient follows from the front alone.
