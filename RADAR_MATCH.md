# Measuring the incoming impact with a clock and reciprocal light

[Lean proof](Checks/RadarMatch.lean) · [Observer audit](OBSERVER_AUDIT.md)

**Result.** In the planar reference experiment, reciprocal timing puts the stationary χ clock at the same measured radius as the incoming beam's extrapolated closest approach. The match is exact at every resolution when that point is a lattice site. Otherwise one can place the clock at the next station outward. Its measured placement error vanishes in the refinement limit. Reading the incoming line requires positive signed energies at both incoming planes.

This addresses the radius. It says nothing about how close the deflected energy actually passes to the source. That would be a different measurement.

## How the ruler works

The sites store χ and Ψ. A clock adds the local χ tick rates. The timing event is the first nonzero transverse χ component 0 from layer one onward. Its timestamp uses the elapsed clock reading up to that event, following [StationClock](LightDeflection/StationClock.lean) and [onsetTime](LightDeflection/TimedPassage.lean). The receiver does not get the arrival index as an input.

Use two separate calibration transmissions on the source-off control. Send the two-site signal from the source location to the station and exchange the endpoints by spatial inversion. Repeat along the other diagonal. These are reciprocal transmissions with the same reference clock rates and fixed offsets, without a material reflector. [freePair, reciprocal and detected](Checks/RadarMatch.lean#L58) prove both histories evolve freely, all four timestamps have actual hits, and the clock offsets cancel. With the travel time as the unit of range,

    R = ((B_receive − A_send) + (A_receive − B_send)) / 2
      = r × firstGap.

Here r counts diagonal intervals and firstGap is the clock time in the populated reference for a single interval. The equality follows from signal propagation and [the clock integral](LightDeflection/StationClock.lean). The same measured scale applies along and across the control beam. A diagonal interval advances the relevant coordinate by two, hence the label conversion is R(1)/2. The analysis uses a common affine chart along these diagonals, including the half-plane receiver positions. This is a timing convention for these directions, without a universal metric assumption.

## Where the clock goes

- [incomingLine](Checks/RadarMatch.lean#L154) uses [the zero-source transverse moment](LightDeflection/JointAngle.lean#L34) at two ordered planes. With positive signed energies their measured centers have the same ordinate. The line through them has its minimum squared separation at forward position zero.
- For a start at (0, r−L, −r−L) with L positive, the clock sits at (0, r, −r). [sameDistance](Checks/RadarMatch.lean#L246) proves the measured range equals that perpendicular distance. The same two-site control flight has a nonzero first χ arrival at that clock. Its rate need not be inferred from the outgoing beam.
- [eventClock](Checks/RadarMatch.lean#L223) proves that for each finite flight the first arrival layer stays fixed for sufficiently weak source strength. The fractional clock deficit measured up to the arrival equals the existing point profile. This uses the same start of the paired records. No uniform source neighborhood across all refinements is assumed.
- [Aligned.preserved](Checks/RadarMatch.lean#L354) reuses the prescribed [6k+1 dilation](Checks/RefinedFlight.lean#L159), receiver planes, launch and phase. The reference range and extrapolated impact agree at every resolution after rescaling. No arbitrary choice of a new beam is needed.
- If the impact label is odd, [bracket](Checks/RadarMatch.lean#L423) selects the next outward station before looking at the deflection. The gap is at most R(1)/2 in native units. [matchingLimit](Checks/RadarMatch.lean#L512) proves the scaled difference goes to zero even with varying station offsets. [roundedCalibration](Checks/RadarMatch.lean#L482) uses a quiet window of 3k ticks before arrival for an upstream launch. This version needs a matched start and end for the two clock records. It does not claim the front passes through that neighboring site.
- The one transverse coordinate equals the full impact in the plane j[0] = 0 by [planar](Checks/RadarMatch.lean#L469). Outside that plane it gives only the projected separation.

## What this supplies to the coefficient test

The profile radius of the clock site in reference coordinates is √2 r. The conversion to reciprocal clock units is λ = R(1)/√2. Apply λ to the profile strength μ as well as the impact. [Measured calibration](Checks/RadarMatch.lean#L382) gives D′ → λμ / R. [Readout and comparison](Checks/RadarMatch.lean#L390) apply the previous observer proof with calibrated axes. With four valid readings the weak angle divided by the clock deficit tests the same coefficient. No value of four was inserted.

The detector is mathematically ideal. [frontDrop](LightDeflection/TipDominance.lean#L45) bounds the first transverse squared amplitude at each subsequent station by one hundredth of the preceding one. There is no claim of a workable fixed noise threshold at arbitrary range, a return from a reflector, or agreement with a pulse-energy travel time. Reference transmission histories are separate from the passing flight. Only the passing flight supplies the angle and its clock deficit.

The remaining dynamical target is [LateControl](Checks/FlightAudit.lean#L59) for the signed carrier readings. The above proof does not supply their positivity at late times, a fixed-cut turn limit, or identification with the escaping energy. The [fixed-waveform obstruction](REFINED_FLIGHT.md) still applies.

## Reproduction

Local working tree on 284352eb. Pinned Gravity dc0c63d3, Metric baecb6ed and Maxwell 8ba1c40f. Public cross-check limited to the cached snapshot. No simulation or dependency change.

Run `python -B -X utf8 verify.py --old` in the prepared project. The standalone checks are separate. With the library built, compile FlightAudit, ObserverAudit and RefinedFlight into the existing Lake build tree before checking RadarMatch.

```powershell
New-Item -ItemType Directory -Force .lake/build/lib/lean/Checks
lake --old env lean -o .lake/build/lib/lean/Checks/FlightAudit.olean Checks/FlightAudit.lean
lake --old env lean -o .lake/build/lib/lean/Checks/ObserverAudit.olean Checks/ObserverAudit.lean
lake --old env lean -o .lake/build/lib/lean/Checks/RefinedFlight.olean Checks/RefinedFlight.lean
lake --old env lean Checks/RadarMatch.lean
```
