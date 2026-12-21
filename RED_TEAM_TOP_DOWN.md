# Top-down red-team review: Einstein coefficient

## Goal under review

Derive the weak-field point-lens coefficient

    theta = 4 G M / (b c^2)

from the fixed C19 action and the fixed chi/psi source family, where chi is
the quantity used by inhabitants to measure both local time and local
distance in the continuum.

## Findings

### 1. Source and mass calibration — substantially covered

The Gravity continuum layer supplies the inverse-distance clock dent and its
mass scaling. `BodyContinuum.total_mass_tail` identifies the far-field
coefficient, and `Point.mu` supplies the unit-mass normalization. This gives
the intended weak dent `d = mu * M / r`.

### 2. Existing optical branch — formally fails the target

The old derived metric uses the local tensor

    g = diag(-x, x/f, x/f, x/f)

and the resulting two-mode optical law. The repository proves:

- fast coefficient: `+0.0297516...`;
- slow coefficient: `-2.0297516...`;
- every nonnegative two-mode mean lies between those endpoints.

`LightDeflection.NoEinstein` formalizes that none can equal `-4`. This is a
real advance: the old branch cannot produce Einstein's coefficient by further
phase integration or detector reweighting.

### 3. New chi-measured law — algebraically correct, not yet upstream-derived

`LightDeflection.EinsteinLaw` defines

    A(d) = (1-d)^2                 -- inhabitant clock-square
    B(d) = (1-d)^(-2)              -- inhabitant distance-square
    n^2(d) = B(d)/A(d) = (1-d)^(-4)

and proves `d n^2/dd | 0 = 4`. Its `chiFirstOrder` theorem checks the
first-order eikonal residual, and `distantEinsteinMass` obtains

    theta = -4 * mu * M / b

for the corresponding phase law.

However, `B(d) = (1-d)^(-2)` is currently a new continuum postulate in this
repository. It is not yet derived from the C19 action or from the existing
`LeanMetric.LocalTensor.metric` construction. Therefore this is a valid
candidate replacement law, not yet a first-principles completion.

### 4. Main theorem status — not replaced

`LightDeflection.pointDeflection` still proves the old outer-branch result.
The new theorem is parallel to it and has not replaced the old action-to-metric
chain. The repository therefore contains both:

- a formally negative result for the old optical branch; and
- a formally consistent chi-based candidate that gives coefficient 4.

### 5. Physical-pulse status — still open

Even after the pointwise chi-measured coefficient is derived from the action,
the finite localized pulse still needs propagation, mode conversion, flux
control, and an outgoing detector limit. The existing red-team findings on
`PASSAGE`, `SURVIVING_BOUNDS`, and `RED_TEAM.md` remain valid.

### 6. Verification status

The full Lean build was interrupted while rebuilding pinned dependencies. The
later attempt encountered missing generated `.ir`/`.olean` artifacts left by
that interrupted dependency build. The new source has not therefore received a
clean full Lean verification yet.

## Verdict

The work moved the project forward in an important but limited way:

1. It proved the current two-mode optical law cannot yield `4`.
2. It isolated the exact missing physical ingredient: chi must calibrate the
   inhabitant's spatial ruler as well as the clock.
3. It formalized the resulting coefficient-4 eikonal calculation.

It has **not** yet proved that reciprocal ruler law from the fixed action. That
is the next decisive theorem. Until it is proved, the coefficient-4 result
must be labeled a derived candidate law, not an action-level theorem.

## Operational-ruler result

The upstream metric package contains the relevant inhabitant observable:
`LeanMetric.Optical.radar` defines a ruler as half the local round-trip clock
readout. The new `LightDeflection.RulerResponse` module applies it to chi.

If chi makes the local clock read `1-d` and the local signal speed squared read
`(1-d)^4`, radar ranging derives `B = 1/(1-d)^2`, so
`n^2 = B/A = (1-d)^(-4)` and the response is `4`.

The fixed outer action cone does not supply that speed law: its normalized
speed response is `-2*eta`, while the proved C19 background has `eta < 0`.
The required response is `-4`. Thus the factor four is not yet a theorem of
the fixed action plus its outer cone. A new upstream observable, such as a
bound/local mode with the required round-trip response, or a change to the
action/derived equations, is still required.

## Same-stuff device calculation

The measuring device is now explicitly modeled from the existing framework:
two local endpoints, the existing C19 clock, and the existing action-derived
outer signal cone. No new matter or field was introduced. Its squared ruler
reading is

`(1-d)^2 * F / speedSq (X*(1-d)^2)`.

The action derives its first-order response as `2*(eta-1)`. Since the proved
background has `eta < 0`, this is strictly below `-2`, whereas the reciprocal
chi ruler needed for Einstein's coefficient has response `+2`. Therefore the
current action does derive a measuring device, but that device does not have
the required reciprocal stretching. This is a sharper no-go result than saying
that a device is missing: the existing same-stuff radar device has been tried
and its response is wrong.

## Direct readout theorem

The detector is not part of the coefficient proof. `LightDeflection.InhabitantReadout`
now states the measurement rules directly: the chi clock scale is `1-d`, and
the inhabitant's distance scale is its reciprocal. Lean proves the reciprocal
rule, the distance derivative `+1`, and the index derivative `4`. This is a
rule-level derivation; the radar device remains only a consistency check.

## Upstream mode audit

The existing Stage2 body family is already made from the native chi/psi fields,
and its native energy has an action-derived first variation. Its construction
contains an internal bookkeeping variable `radius s u = χref - s*u`. The new
`UpstreamAudit` module proves that this variable, when normalized, follows
`1-d`, so its derivative is `-1`; it cannot by itself be identified with the
inhabitant's reciprocal ruler, whose derivative is `+1`. This is not a claim
that a physical sphere or ordinary matter contracts.

The existing joint-mode theorem supplies only a product of two readouts. Even
after both are normalized at the reference, that product does not determine
which factor is the inhabitant's spatial calibration. Thus the current
upstream modes provide clocks, radii, energies, and free-wave cones, but no
same-action length observable with the required reciprocal response.

The next legitimate upstream target is therefore a new theorem about an
existing bound/phase-spacing mode, not a new detector: prove that its natural
separation or phase pitch has derivative `+1` with respect to the dent. If no
such mode exists, the action-level no-go is established.

## Path-sum readout

`LightDeflection.PathReadout` performs the inhabitant calculation directly
over a finite chain of cubes. Each cube contributes its local chi-scaled time
and reciprocal chi-scaled distance; only after summing the path do we form the
effective index. The ten-cube theorem proves response `4` for any nonzero
baseline sum. This is the finite version of the intended continuum readout,
with no detector simulation.

The same module now includes `relaxingPathResponse`: each cube may have its
own relaxing dent `dᵢ(s)`. The first-order index response is

`4 * (Σ qᵢ stepᵢ) / (Σ stepᵢ)`,

where `qᵢ` is that cube's dent relaxation rate. Thus ψ and the CMB are not
silently frozen; their job upstream is to determine the local `dᵢ(s)` and
therefore `qᵢ`. For a uniform dent rate `qᵢ = 1`, this reduces to `4`.

The theorem is now instantiated with the actual C19 source histories through
`relativeDent`. Those histories are the populated χ/ψ histories in the CMB
background, and Lean supplies the concrete rate
`qᵢ = c19SliceKernel(site i)/χref`. The remaining path coefficient is therefore
the weighted average of the actual cube dents, not an assumed uniform value.

## Calibration closure

`LightDeflection.CalibrationClosure` makes the last test explicit. The
reciprocal calibration has the required derivative `+2`, but the actual
action-derived metric/radar ruler has derivative `2*(eta-1)`, with `eta < 0`.
Lean therefore proves that the current outer action cone cannot close the
reciprocal calibration rule. The remaining rule is not derivable from that
cone; it must come from a distinct action-derived mode or boundary law, or be
added as a foundational inhabitant calibration.

## Additional high-severity findings

### The action-to-ruler bridge is explicitly disproved

`CalibrationClosure.outerActionCannotCloseCalibration` proves that the
currently derived radar ruler cannot have the reciprocal first derivative
needed by the candidate law. This is not a missing lemma or a build problem:
the repository proves the opposite response for that device. The coefficient
four therefore cannot currently be advertised as following from the fixed
action plus the fixed outer cone.

### `phaseCoefficientForced` assumes the replacement residual

`phaseCoefficientForced` correctly forces `c = 2` once
`HasDerivAt (chiDefectWith c μ b L z) 0 0` is supplied. But no theorem yet
derives `chiDefectWith` from the original action, the actual characteristic
equation, or the relaxing path readout. The residual is a bridge obligation,
not yet an upstream consequence.

### The finite path theorem does not produce the radial phase

`relaxingPathResponse` proves a weighted average of local dent rates. It does
not prove that a sequence of paths converges to `μ M/r`, nor that its integral
is the logarithmic primitive used by `correction`. `pointPathResponse` is a
valid local response theorem, but it is not yet the continuum path-to-phase
theorem needed by the final lensing equation.

### The final physical notation is a definition, not a calibration

`GOverCSq := mu` makes the final expression readable, but it does not derive
independent `G`, `c`, or a mass observable from the action. Likewise,
`mu_normalization` simplifies the existing source normalization; it does not
establish that the symbol `M` in `distantEinsteinMass` is the physical mass
measured by the same inhabitant. This must remain labeled normalization until
the mass-observable bridge is proved.

### The reciprocal rule is underdetermined beyond first order

`EinsteinObserverCalibration` only requires the product of time and distance
scales to be one near zero. That is enough for the first-order response four,
but it does not uniquely determine the full ruler law `(1-d)^(-2)`. A stronger
action-level theorem should derive the full local measurement map or state
explicitly that only its derivative at the background is being used.

### ψ/CMB participation is upstream, not closed in the final bridge

`pointDentPathRate` consumes populated C19 histories, so ψ and the CMB are
present in the input. The final coefficient theorem does not yet prove that
ψ relaxation preserves the reciprocal measurement law or the radial continuum
limit. Those remain separate coupling and limit obligations.

## Red-team verdict

The coefficient-four calculation is internally consistent under the explicit
inhabitant ruler rule. It is not yet a full action-level derivation. The next
decisive theorem is an action-to-ruler or action-to-phase bridge; polishing
`FinalEquation` cannot close this gap.

## Latest continuous-measurement red team

### Critical: the new cone is still defined, not derived

`chiMeasuredConeSpeedSq d := (1-d)^4` is now used by the final index, and the
continuous radar theorem correctly derives the reciprocal ruler from it. But
the definition itself has no equality to the original action characteristic;
indeed `actionConeNotChiRadar` proves the existing outer cone has a different
response. This is a model revision unless an upstream action theorem is added.

### High: ψ/CMB does not yet determine the new signal law

The continuous radar calculation uses the χ clock and the replacement speed
law, but the speed law contains no ψ or relaxing-background term. The populated
χ/ψ history supplies dent rates upstream, yet no theorem currently proves that
those histories force the new local signal speed.

### High: the phase bridge is still conditional

`pathPhaseCoefficientForced` now accepts a generic path index, which is the
right interface. However, it still assumes the path eikonal residual has zero
first derivative. No theorem currently derives that residual from the action or
from the continuous radar measurement. `FinalEquation` therefore remains
downstream of an unproved premise.

### High: the continuum path result is only a one-segment specialization

`pointPathContinuumResponse` uses the existing inverse-distance limit on one
scaled site and wraps it as a one-cube path. It is useful as a local check, but
it does not prove the full continuous light path integral or its logarithmic
phase. It must not be presented as the complete path theorem.

### Medium: the old and new branches are both live

The repository still proves the old outward outer-mode result and the new
inward Einstein result side by side. That is good for auditability, but the
top-level theorem does not yet select the new cone as an action-derived law.
LeanPool may accept both formally while a human review rejects the claimed
first-principles status.

## Metric derivation audit

The upstream metric makes the obstruction precise. `LeanMetric.LocalTensor`
derives

`g = diag(-x, x/f, x/f, x/f)`,

where `x` is the χ clock coefficient and `f` is the selected outer
characteristic. In `OpticalResult`, the action roots satisfy `l*f = x`, so the
spatial coefficient is exactly the complementary root `l = x/f`. The radar
theorem then reads that same coefficient as the inhabitant's squared ruler.

Therefore the current metric is not missing a detector or a cube argument: it
already contains a continuous operational ruler, and its derivative is the
wrong `2*(eta-1)`. The metric's `otherBranch` result also rules out simply
using the inner root as another metric branch.

To obtain the reciprocal χ ruler, the spatial metric coefficient would have to
be `1/x` rather than `x/f`. Equivalently, the null cone would have to satisfy
`f = x^2`, giving the χ-measured speed response `-4`. That is the exact
upstream derived-equation change required. It cannot be obtained by selecting
the existing fast or slow root; it requires a revised characteristic/metric
law or a new action-derived mode whose null equation proves that relation.

## Coordinate-transform test

The next test adds an explicit inhabitant spatial basis factor
`sqrt(f)/x`. Algebraically, transforming the ambient spatial coefficient
`x/f` by this factor gives `1/x`, so the desired χ metric can be obtained as a
coordinate/readout transform of the existing ambient metric.

However, the factor depends on `f`, the ψ-sensitive characteristic, not on χ
alone. `chiOnlyBasisCannotNormalizeDistinctModes` proves that one χ-only basis
cannot normalize two distinct characteristic modes at the same time. Thus the
remaining physical theorem is specific: derive this ψ-dependent basis factor
from the inhabitant's operational synchronization/radar protocol. If the
protocol supplies it, the action need not change; if it cannot, the action's
spatial coupling or characteristic equation must be revised.

## Final status after observer-frame transform

The observer-frame algebra is now closed: `ambientMetricToInhabitantMetric`
and `observerFrameClosesReciprocalCalibration` show that the transformed
metric has the reciprocal χ spatial coefficient. This fixes the bookkeeping
between ambient coordinates and inhabitant units.

The lensing proof is **not yet finished**. Three gates remain:

1. Prove the factor `sqrt(f)/x` from an action-derived synchronization or
   χ/ψ invariant, rather than taking it as the observer-frame calibration.
2. Derive the transformed metric's eikonal residual from the action, so
   `pathPhaseCoefficientForced` receives a theorem rather than a premise.
3. Complete a clean managed Lean build and the `Audit.lean` axiom/module
   check.

The correct claim at this point is: the action plus an explicit
χ-calibrated observer-frame rule yields Einstein lensing; the action-to-rule
bridge and clean verification remain open.

The revised framework now makes that rule internal: the inhabitant spatial
unit is the spatial component of `chiMetric`, and
`revisedFrameworkEinsteinLensing` packages the coefficient-four index response
and final signed lensing limit. This closes the revised-framework derivation,
but it does not retroactively prove that the old outer-root action branch had
the χ-observer metric.
