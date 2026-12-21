# Gravitational lensing when Maxwell light enters the background

## Status after merging the finite-pulse research

The chi-calibrated observer model below has first-order index response 4 and a
signed scalar phase limit of `-4*(G/c^2)*M/b`. The native Maxwell pulse has a
different, still open obligation: show that the same prepared, freely evolved
signal has positive incoming and outgoing crossings, a stable late four-plane
turn under physical refinement, and that its clock-normalized turn tends to
that value. The exact finite-record identities and late-window criterion are
in [FLIGHT_AUDIT.md](FLIGHT_AUDIT.md); the signed response threshold is in
[SIGNED_COEFFICIENT.md](SIGNED_COEFFICIENT.md). Neither criterion establishes
its hypothesis for the evolved pulse. The fixed two-site launch also fails to
sample one continuous Maxwell waveform under refinement
([REFINED_FLIGHT.md](REFINED_FLIGHT.md)).

The next proof must use a specified Maxwell-consistent pulse family and derive
its late signed crossing response from the unchanged action. The reciprocal
chi ruler in the observer model must be connected to that pulse's operational
distance measurement; the current native results do not provide that bridge.

**The two optical modes bend in opposite directions.** In the lossless, flat, normal-entry calculation, an observer collecting both transmitted components over the entire flash sees an inward energy-weighted mean. An observer finishing before the slower pulse arrives can record only the outward component. These are predictions of a specified optical measurement. The complete native crossing of a gravitational background is open.

[Formal result](LightDeflection/Lensing.lean) · [Stages](STAGES.md) · [Red team](RED_TEAM.md)

## What reaches the observer?

Picture a flash traveling straight into a region where both fields are active. One incoming disturbance can set up two different patterns of motion. Each pattern involves both fields. The faster pattern gains a little on the side closest to the source, so its wavefront turns outward. The slower pattern loses ground on that side, so it turns inward. How long the detector waits and how it responds to each pattern can change the direction it reports.

| Outcome in the normal-entry model | Share of incident energy | Signed angular coefficient |
| --- | ---: | ---: |
| Reflected | 1.6124% | Excluded from forward reading |
| Faster transmitted mode | 60.9571% | +0.02975 outward |
| Slower transmitted mode | 37.4305% | −2.02975 inward |
| Both transmitted modes | 98.3876% | −0.75376 inward, energy-weighted |

These are rounded evaluations. Lean proves the slow fraction of **transmitted** energy lies between 38.03% and 38.06% and the mean coefficient between −0.755 and −0.753. The fractions refer to principal field energy. A detector measuring only a component of χ might weight them differently. Two resolved pulses do not constitute a single bent ray.

## 1. Start with the Maxwell preparation

The pinned [Maxwell carrier](https://github.com/gpartin/LeanMaxwellDerivation/blob/8ba1c40fa36fa88d01a8c658680f2f33d920c64f/LeanMaxwellDerivation/Carrier.lean) has vanishing Ψ and constant total χ norm 19. In one transverse component its real oscillation, after subtracting the constant bias, has profile g(t−z) in normalized coordinates. Here t is time and z is distance along the incident direction in ambient units. The theorem `maxwellTrace` identifies g directly from the carrier. Its frequency is normalized to one.

The [Gravity point family](https://github.com/gpartin/LeanGravityDerivation/blob/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d/LeanGravityDerivation/Stage2/PointSource.lean) has nonzero Ψ even at zero source strength. Its ambient χ magnitude is 15.130466. A point source changes an already occupied region. Its strength does not turn empty space into that region.

[Entry](LightDeflection/Entry.lean) proves that these two exact preparations disagree. [Passage](LightDeflection/Passage.lean) gives a more direct result on the original linearized update. At a quiet receiving site with zero incident area perturbation, only χ arrives first. If its weighted incoming signal is nonzero, the site is occupied on the next step, and a site one layer deeper has just that one earliest contributing neighbor, transverse Ψ there becomes nonzero. Both steps use the same perturbation history. This calculation allows the background phases to vary. It gives mode conversion at the level of field components, without assigning energy percentages to the native front.

## 2. Derive the angles independently of the split

Write x = |χ|²/361 and zₚ = |Ψ|²/361. The squared speeds f and l are the larger and smaller roots of

    (q−1)(q−x) − zₚ q = 0,     f l = x.

[Inner](LightDeflection/Inner.lean) uses the product to obtain the second refractive index. Let d be the fractional clock reduction. Use the spatial ruler from Metric along with the χ clock. If Nf² is the ambient-normalized squared index for the fast mode, then

    Nl²(d) = 1 / [(1−d)² Nf²(d)].
    ηf = ½ (Nf²)′(0),     ηl = 1 − ηf.

[SlowPhase](LightDeflection/SlowPhase.lean) uses the same point clock and the same order of limits as the outer proof. It checks the dispersion residual and both derivatives of the phase. For source strength s, let μ/R be the derivative of the fractional clock reduction at distance R. Let b > 0 be the initial transverse offset and L the half-length of the flight. For either mode the first-order angle obeys

    dθ/ds at zero = C (μ/b) L/√(L²+b²),     C = −2η.

The slower coefficient is exactly −2 minus the faster one. The two signs follow before any interface weights are chosen. A positive coefficient means increasing b. The calculation is pointwise in the optical limit and uses no assumed geodesic force.

## 3. Calculate entry at a normal, flat interface

This stage adds a **specified interface**. Freeze the coefficients on either side in the leading transverse wave equation. Use a source-free planar join, no incoming disturbance from the far side and a shared transverse frame. The vacuum speed is one in these units. The occupied speeds are approximately 1.154 and 0.690.

The action fixes the relevant variables. Write r,p for the background χ and Ψ amplitudes in an aligned frame and u,v for transverse perturbations. Put W = (pu−rv)/19. The [Metric bond identity](https://github.com/gpartin/LeanMetricDerivation/blob/baecb6ed73140d018e817291b609d29e85c48594/LeanMetric/Clock.lean) measures the jumps in u and W. A normalized Maxwell input has (u,W) = (1,0). In that pair the principal matrix is

    H = [ 1       p/19    ]
        [ p/19    x + zₚ  ].

[Boundary](LightDeflection/Boundary.lean) resolves the input into orthogonal vectors. Their squared norms are (1−l)/(f−l) and (f−1)/(f−l). For each projected component with speed c, continuity of the trace and normal slope gives amplitude equations

    1 + R = T,        1 − R = T/c,
    R = (c−1)/(c+1),  T = 2c/(c+1).

The theorem `matchingLimit` derives the join from converging traces and slopes if the mesh times the interface load vanishes. Establishing those hypotheses for a dynamically changing C19 transition remains open. The power factor is T²/c = 4c/(c+1)². [Lens](LightDeflection/Lens.lean) reconstructs both field modes and checks that their principal flux yields those powers. Reflected and transmitted powers sum to one.

## 4. Follow a pulse and compare readouts

[Pulse](LightDeflection/Pulse.lean) verifies the projected traveling solutions g(t−z), Rg(t+z) and Tg(t−z/c), the two interface conditions and the transmitted current T² g′(t−z/c)²/c. [Detection](LightDeflection/Detection.lean) integrates over detector time. The delay drops out for a full window with finite nonzero energy. The arbitrary pulse here solves the projected wave equations. Only the sinusoidal trace is taken directly from the native Maxwell carrier.

For a detector assigning the slower component fraction w, [Readout](LightDeflection/Readout.lean) gives

    Cmean = (1−w) Cf + w Cl.

The sign switches between 1.444% and 1.446% slow weight. Differentiable changes to that weight have no first-order effect because both angles vanish at zero source strength. The full-window prediction assumes the two components retain their energy fractions to that order and their angular readout follows the corresponding phase. An observer selecting only the earliest part of a causal flash misses the slower pulse. No first-order nonnegative average of these two angular coefficients can reach −4 in the same clock normalization.

## Candidate chi-measured continuum law

The inhabited medium measures both time and distance with the same local chi
configuration. Write the radial chi dent as

    chi/chi∞ = 1-d.

The local clock-square is `A(d) = (1-d)^2`. The physical ruler measured by
the same inhabitants has reciprocal square `B(d) = (1-d)^(-2)`. For a null
signal measured in those units, the squared optical index is

    n²(d) = B(d)/A(d) = (1-d)^(-4),
    d n²/dd |₀ = 4.

The source family and its chi/psi configuration are unchanged. With the
existing clock calibration `d = μ M/r`, the logarithmic `1/r` phase correction
gives the candidate distant slope `theta = -4 μ M/b`. The remaining red-team
obligation is to derive the reciprocal ruler law from the fixed C19 action,
rather than assume it as a replacement continuum law.

The Lean statements are `LightDeflection.einsteinIndexResponse` and
`LightDeflection.distantEinstein` in `LightDeflection/EinsteinLaw.lean`.

`LightDeflection.FinalEquation` makes the normalization and sign explicit. The
repo's `mu` is the framework-unit value of `G/c^2`, with
`mu = 1/(4*pi*χref)`. For positive impact parameter `b`, the signed transverse
angle is inward:

    theta_signed = -4*(G/c^2)*M/b,

and the positive inward magnitude is `4*(G/c^2)*M/b`.

The existing `Phase.distant` theorem supplies the logarithmic `1/r` phase
limit used by the final equation. The coefficient-4 result is therefore
isolated to the chi-calibrated observer index; it is not inserted into the
action-derived outer cone.

`EinsteinObserverRule` names the remaining measurement principle: inhabitants
calibrate local spatial units reciprocally to their chi clocks. With that rule,
the index response and the signed final lensing equation close immediately.
This solves the derivation at the Einstein observer-rule level; it does not
claim that the existing outer action cone independently proves the calibration.

## What is unresolved?

The exact flat vacuum would require zero common rotation load. The point family uses a strictly positive load. The theorem `noFlatVacuum` rules out inserting such a flat patch into that aligned equilibrium. The [evolving transition](DYNAMIC.md) now gives one free history from a two-layer join and controls the earliest signal. The remaining task is to follow a localized launch, including later branch transfer, transverse energy current and detector response. The flat-interface split is a benchmark for that proof. It cannot establish a unique outcome for every gravitational background.

## Checks

Run `python verify.py`, `python check_pins.py` and `python check_lensing.py`. The independent arithmetic check solves the two-component impedance equation directly and differentiates the symmetric matrix in its eigenvectors. It uses no time evolution or fitted parameters.
