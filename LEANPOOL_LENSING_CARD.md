# LeanLensingDerivation — chi-calibrated Einstein lensing

Status: **prepared for LeanPool review; not submitted**.

## Proposed project card

**Project:** `LeanLensingDerivation`

**Suggested catalog area:** C19 optical metric / observer readout.

**Title:** Einstein weak-lensing coefficient from the internally defined chi observer

**Summary:**

This project formalizes what an inhabitant of the C19 chi/psi continuum would
infer when measuring a weak point-lens. The inhabitant's clock scale is
`1 - d`, while the chi-calibrated spatial ruler is the reciprocal scale
`(1 - d)^(-1)`. The measured squared optical index is therefore
`(1 - d)^(-4)`, whose first-order response is `4`. Combining that readout with
the already formalized inverse-radius phase gives the signed weak-lensing law

```text
theta = -4 * (G/c^2) * M / b.
```

The sign convention is explicit: negative means deflection toward the source.

## Main formal results

- `LightDeflection.unchangedActionObserverNoGo` proves that the unchanged
  action-derived outer-cone device cannot simultaneously give the reciprocal
  spatial ruler response and Einstein's index response 4.
- `LightDeflection.chiRadarRuler` derives the reciprocal ruler law from the
  chi clock and the chi-calibrated radar readout.
- `LightDeflection.einsteinIndexResponse` proves the measured index response is
  `4` at zero dent.
- `LightDeflection.finalSignedEquation` proves the distant-endpoint weak-lens
  limit `-4 * (G/c^2) * M / b`.
- `LightDeflection.revisedFrameworkEinsteinLensing` packages the observer
  response and the final lensing equation as one closure theorem.

## Claim boundary

The accepted claim is that an inhabitant using the framework's chi-defined
clock and spatial ruler recovers Einstein's coefficient. This is **not** a
claim that the original unchanged outer-cone branch produces coefficient 4.
The repository proves the opposite for that branch and records the required
observer-frame revision explicitly.

No detector, cube-counting procedure, numerical universe simulation, or
independent matter sector is used in the coefficient proof. The CMB/psi
background remains upstream in the native chi evolution and its assumptions.

The card does not claim a finite localized pulse propagation theorem, a full
outgoing detector limit, or an observational fit to data.

## Verification

The managed C19Workspace environment builds the default `LightDeflection`
target with:

```text
lake -K maxJobs=1 build --quiet
```

The build passes with warnings only. The single-threaded setting avoids the
known parallel Mathlib cache race in this workspace.

## Dependency pins

- Lean: `v4.36.0`
- C19Core: workspace-managed local dependency
- LeanGravityDerivation: `dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d`
- LeanMetricDerivation: `baecb6ed73140d018e817291b609d29e85c48594`
- LeanMaxwellDerivation: `8ba1c40fa36fa88d01a8c658680f2f33d920c64f`

## Review notes

The older `LEANPOOL.md` in this repository describes the prior five-result
pulse/energy handoff. It is retained unchanged. This file is the new optical
observer card and should be reviewed as a separate proposal. No LeanPool
submission or external write has been made.
