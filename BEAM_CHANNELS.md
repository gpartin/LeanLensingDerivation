# Two wave patterns in one Maxwell flight

This check uses the existing complex populated history, the same upstream tandem pulse, the matched zero-source control and the four ordered receivers. No simulations or new propagation assumptions enter the finite beam identity.

## What the receivers measure

[BeamChannels.lean](Checks/BeamChannels.lean) uses the two reference polarizations identified independently of lensing by [BranchID](LightDeflection/BranchID.lean). If x is the transverse χ component and y the transverse Ψ component rotated into the same frame, the coordinates are

    L = (y − b x)/(a − b)        H = (a x − y)/(a − b)
    x = L + H                    y = a L + b H

Here a and b are the low and high polarization ratios at the launch pitch. The letter b in this local algebra is unrelated to the impact distance. At both prepared layers and the selected input pitch, the H share of x lies strictly between zero and 1/401. This says nothing by itself about escaping energy. These coordinates span samples including reflected and converted waves. They do not identify every sample as a pure forward wave of one frequency.

The measured current is quadratic. Its first variation pairs the control with the response to the source. At each receiver the signed moment consists of LL + HH + HL + LH. Each term uses the native equations through PulseInteractions.rates. Each plane keeps its own full control energy. The turn is the incoming slope minus the outgoing slope. Positive means inward. The theorem `endpoints` checks equality with the force moment including final storage and the cutoff times the final skew. The theorem `observed` uses the common direction and calibrated clocks on that very flight.

The mixed terms are signed. Hold the final aperture and denominators fixed while taking successive differences of their partial angle. Write Xₙ for that complex difference, with the imaginary part obtained by rotating the low coordinate by a quarter turn. Let q be the relative phase advance of the two reference waves. For N ≥ 1 the mixed contribution is the real part of

    [q X_(N−1) − X₀ − Σ_(n=0)^(N−2) (X_(n+1) − q Xₙ)] / (q − 1).

The two advances differ. The sum measures departures from a steady relative rotation, including changes of amplitude. This exact cancellation uses only the recorded samples. It does not assert that the departures are small. Theorem `refined` bounds the discrepancy from LL + HH after scaling by the clock profile and the existing mesh, before taking any limit. It preserves the discrete preparation of [RefinedFlight](Checks/RefinedFlight.lean), which itself distinguishes this launch from a resampled smooth pulse.

## What the single-ray shortcut can tell us

Under the [local ray approximation](Checks/MaxwellRay.lean) at the reference pitch, the clock-corrected low pattern has a negative coefficient. The other pattern has a coefficient strictly between 4 and 104. These are analytic inequalities in the relative clock-dent convention. The upper bound is deliberately loose. Theorem `fixedDirection` sharpens the initial estimate in `fixedWeights`. On either forward bond depth at the reference pitch the isolated low-pattern current in the uniform control exceeds 800 times the isolated high-pattern current. Combining the two ray coefficients with those currents as fixed weights and dropping interference gives a strictly negative coefficient. That prescription predicts outward bending and excludes 4. It does not constrain the actual outgoing weights to equal their input values.

## Open optical question

The direct part of the scattered response and the signed departures from steady relative phase still need a joint estimate at late times with escaping positive flux. The direction of the complete pulse and its large-impact coefficient are undetermined. No equality between the clock-dent mass scale and an independently measured gravitational mass has been used.

Run `lake env lean Checks/BeamChannels.lean` after building the imported checks and their dependencies. This standalone check is separate from the owner's root audit.
