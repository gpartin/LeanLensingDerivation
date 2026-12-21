# Light deflection with observers' clocks and rulers

[Lean checks](Checks/ObserverAudit.lean) · [Late-window criterion](FLIGHT_AUDIT.md)

**Finding.** A clock near the path can replace the explicit distance factor in the weak deflection test if it samples the same reference radius as the impact. This removes a common length conversion. It does not establish the radius match, the escaping direction, or a value of four.

## What an observer would compare

1. In the source-off control, establish forward and sideways scales by timing reciprocal signals with χ clocks. Use two incoming and two outgoing receiver planes. Measure the perpendicular separation from the source location to the extrapolated incoming line. Call this impact b. The site index locates a receiver. Neither a site count nor an update count supplies a physical length or elapsed time.
2. Choose a stationary clock at that same reference radius, outside the source. Compare its elapsed times in matched source-on and source-off intervals before the signal arrives. Write D = 1 − τ_on/τ_off. A clock that runs slower has D > 0. Use matched endpoints independent of the lensing delay. The theorem uses equal update windows on paired histories. Realizing that pairing by exchanged signals is an additional requirement for an internal observer.
3. At each plane form the signed energy-weighted transverse center about the control axis. Measure each heading from the change in center divided by the forward separation, taking arctan. The incoming heading minus the outgoing heading is θ, positive inward. The symmetric control has zero heading. Keep each plane's own denominator and retain returning energy.
4. At a fixed recording cut, compare θ with D as the source tends to zero. Both vanish in the control. Take the weak ratio first, then refine at fixed geometry, complete the encounter and finally increase b. Do not exchange these limits.

In the clock normalization the point profile has first variation μ/d at reference radius d. If A is the weak angle response to the same source, the ratio gives

    C_cut = A / (μ/d) = d A / μ.

At d = b this is the requested quantity at that cut. With a clock at another radius, multiply by b/d in the same reference geometry. If every reference length changes units by λ, b and the length parameter μ acquire the same factor. The ratio is unchanged. A differential calibration error between axes or an incorrectly placed clock can change the answer. The station distance condition in Lean uses the profile coordinate d. Applying it to measured b requires the mapping between the two, including any anisotropy. A χ delay measured on the deflected pulse itself cannot serve as that independent calibration.

**Test of four.** In the ordered limits, the normalized difference (A − 4 D′)/D′ must tend to zero at matched radius. Merely showing A − 4 D′ tends to zero at large b is insufficient because D′ itself decays. The comparison is to four in the prescribed weak clock profile, without a separate mass calibration.

## Checked reduction

| Result | Precise input and output |
| --- | --- |
| [headingRate and angleRate](Checks/ObserverAudit.lean#L32) | For a centered control with positive signed energies, each receiver may have its own differentiable transverse multiplier and each span its own inverse axial multiplier. Their products must equal one at zero source on each span. The scale derivatives multiply zero control displacements. The weak turn is exactly the existing [PulseFlyby.turn](LightDeflection/PulseFlyby.lean). |
| [sameFlight](Checks/ObserverAudit.lean#L85) | The clock reads the very same lit history with `Modes.setup j`. For m > 0 and depth(j) + 2m ≤ depth(clock), [clockRatio](LightDeflection/ClockWindow.lean#L44) turns the duration ratio into the point dent. For nonzero clock slope the weak ratio is the turn divided by the clock slope. |
| [clockLimit](Checks/ObserverAudit.lean#L106) | [windowResponse](LightDeflection/ClockWindow.lean#L61) gives positive limiting slowing μ/d for a quiet window and h times the site's reference radius tending to d > 0. The derivative is eventually positive. This does not depend on an assumed speed for the flying pulse. |
| [normalizedReading](Checks/ObserverAudit.lean#L123) | With source σ/h the finite angle and the clock each acquire a factor 1/h. The observed weak ratio cancels it exactly. |
| [clockTest](Checks/ObserverAudit.lean#L161) | For any candidate C, convergence of this ratio is equivalent to convergence of d times the refined turn derivative to Cμ. It supplies neither convergence nor measurability. Apply it to physically valid records only. |

These results cover multiplicative scales on **already centered** readings at fixed cuts. They do not remove a moving reference axis, mismatched timing, field-dependent changes to the energy weights, or a spatially varying conversion inside one detector. They do not cancel background dynamics. Match radiation and expansion and retain mixed corrections.

## Reuse audit

| Source | What transfers and where it stops |
| --- | --- |
| Metric [Clock](../LeanMetricDerivation/LeanMetric/Clock.lean), [Ranging](../LeanMetricDerivation/LeanMetric/Ranging.lean), [StandardFrame](LightDeflection/StandardFrame.lean) | In the homogeneous construction the clock rate is abs(χ)/19. With x = abs(χ)²/361 and selected outer squared speed f, the local spatial factor is √(x/f). The choice of ranging mode matters. The measured signal must realize the speed in the radar formula. The mode calculation alone cannot select the escaping packet. |
| Newer Metric [MaterialClock](../LeanMetricDerivation/LeanMetric/MaterialClock.lean), [Synchronization](../LeanMetricDerivation/LeanMetric/Synchronization.lean), [Echo](../LeanMetricDerivation/LeanMetric/Echo.lean) | Adjacent longitudinal Ψ readings recover the clock on the uniform orbit with nonzero material amplitude and a known step. Closed travel times remove station offsets. The local two-update return includes all return paths. It supplies no identified distant reflector or measured Maxwell range. |
| Gravity [point profile](../LeanGravityDerivation/LeanGravityDerivation/Stage2/PointSource.lean), [StationClock](LightDeflection/StationClock.lean), RedShift [Reading405](../LeanRedShiftDerivation/Bridge/Reading405.lean) | The existing clock integral and point derivative apply before arrival. The redshift stationary train has unit endpoint ratio in its own preparation. Use the same-flight result here. After arrival [clockSplit](LightDeflection/ClockWindow.lean#L33) retains the changing field. |
| [Reciprocal](LightDeflection/Reciprocal.lean), [SharedRange](LightDeflection/SharedRange.lean), [TimedPassage](LightDeflection/TimedPassage.lean) | Reciprocal records cancel fixed clock offsets. The diagonal reflection exchanges depth and lateral labels. The timing construction uses a broad test aperture, different from the two-site flight. Positive detector weights alone do not establish a positive transit lag. Equal physical scales for these spans still need justification. |
| Maxwell [Medium](../LeanMaxwellDerivation/LeanMaxwellDerivation/Medium.lean), [Response](../LeanMaxwellDerivation/LeanMaxwellDerivation/Response.lean), [packet balance](../LeanMaxwellDerivation/Packets/MaxwellPackets/Balance.lean) | Three unchanged full vacuum χ layers with bounded material density force zero middle-layer Ψ. This allows a matching transverse readout despite changed fields. Response bounds electric and magnetic errors given a local error envelope. The two-mode example prevents a universal identification of centered momentum with optical momentum. It is a different experiment. |
| Actual [carrier](LightDeflection/CarrierEnergy.lean), [net crossing](LightDeflection/CarrierPass.lean), [packet comparison](Checks/PacketBalance.lean) | The detector sums signed transport of complex χ component 0. Both χ and Ψ drive it. The separate all-component transfer is not this observable. The packet comparison gives a direction identity under endpoint clearance. Late clearance or a sufficiently small projected error on the actual flight remains open. |

## What remains

The next dynamical input is still [FlightAudit.LateControl](Checks/FlightAudit.lean#L59). For the same flight at two sufficiently late cuts, prove four positive signed readings at both cuts and bound the signed change of the two headings together, including returns. Use the same pre-arrival clock denominator for both. It tends to a positive number at each fixed impact, so it cannot make an unsettled turn converge. Fixed-time refinement and identification with escaping Maxwell light are also required. The [launch obstruction](REFINED_FLIGHT.md) still applies whenever adjacent samples coalesce in measured time. A shrinking two-site pulse does not automatically represent the same continuous input. No alternate launch or simulation was used.

## Provenance

Local lensing working tree on 284352eb, Gravity dc0c63d3, C19Core 256162ba. Lensing pins Metric baecb6ed and Maxwell 8ba1c40f. Newer local Metric 78c2e905, Maxwell 880d86a2 and RedShift 50295ee6 were source comparisons only. Sibling links assume the local C19 layout. Public discovery used the cached snapshot. Live completeness was not verified. No dependencies or launch settings changed.

The standalone check is `lake --old env lean Checks/ObserverAudit.lean`. The owner verification is `python -B -X utf8 verify.py --old`. The standalone file is separate from the library build.
