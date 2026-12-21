# What is held fixed when the lattice is refined?

[Lean checks](Checks/RefinedFlight.lean) · [Original late-window test](Checks/FlightAudit.lean#L59)

**Result.** The two-site launch cannot sample a single continuous physical Maxwell waveform as the mesh tends to zero. Its first two values stay a fixed distance apart while the time between them tends to zero. This obstruction occurs in the preparation itself, before the lens can affect the signal. A shrinking pulse may still have a limiting angle. `FlightAudit.LateControl` for that family remains open.

## What the field actually does

Take the complex transverse component χ[0] on the actual lit run with `Modes.setup j`, including the gravitational background. The two setup layers are fixed by [the splice](LightDeflection/Packet.lean) and the two-site mask. [`locked`](Checks/RefinedFlight.lean#L51) proves the following for **every** location j and source strength.

| Squared change in χ[0] | Fixed launch | Fixed physical Maxwell carrier sampled more finely |
| --- | ---: | ---: |
| Between time layers 0 and 1 at j | 22/361 | tends to 0 |
| Between j and its rear site at time 0 | 3 | tends to 0 |

These are squared complex differences, not energies or angles. The first value follows from `Wave.phase_exact` and [`launchSymbol`](LightDeflection/OccupiedLaunch.lean). The second follows from the phase separation 2π/3. The numbers hold even if the source strength changes with the mesh. A common phase rotation cannot remove a difference of this size.

The pinned [Maxwell sampling theorem](https://github.com/gpartin/LeanMaxwellDerivation/blob/8ba1c40fa36fa88d01a8c658680f2f33d920c64f/LeanMaxwellDerivation/Sampling.lean) sends the carrier pitch to zero with the spacing. The [setup](LightDeflection/LaunchScores.lean#L7) fixes it at π/3. [`mismatch`](Checks/RefinedFlight.lean#L84) separates the two preparations by positive margins. No replacement pulse was used to compute a deflection.

The obstruction is more general than the sampling convention. [`noTrace`](Checks/RefinedFlight.lean#L290) excludes any continuous time trace at the same emitting point, even allowing errors that vanish under refinement. A trace continuous at time zero would have the two samples approach the same complex value. Their squared difference stays 22/361. [`unbounded`](Checks/RefinedFlight.lean#L99) shows that dividing by the squared sampling interval gives a quantity tending to infinity.

## The controlled geometry

For a base flight with run `Modes.setup j` and label `lateral j`, use the following family. This is an explicit choice of mesh sequence for the check. The obstruction above holds for arbitrary positive time spacings tending to zero.

* Set m = 6n + 1 and h = 1/m. Move site j to mj. At n = 0 the prescribed original flight is recovered.
* Represent every plane t by mt − 3n. The detector sits at the half-integer t − 1/2, so its rescaled position is exact. The four planes keep their order and spacings in reference coordinates.
* The multiples of six keep the absolute carrier phase modulo a full turn. [`exactSeed`](Checks/RefinedFlight.lean#L219) checks the complex transverse samples on both lit sites and both layers, not just an intensity. The two sites still occupy only two lattice positions. Their depth separation shrinks to zero in reference units.
* At time T ≥ 0 take the integer part of T m / firstGap. [`timed`](Checks/RefinedFlight.lean) uses `Ranging.uniformWatch` on the zero-source reference. The cuts are monotone and the rescaled clock reading converges to T. [`clockDiverges`](Checks/RefinedFlight.lean#L248) applies the time-change result to this clock.
* [`fixedRadius` and `sameLens`](Checks/RefinedFlight.lean#L267) preserve the radial coordinate and apply Gravity's `continuum_point` with source σ/h away from the origin. This checks the reference lens, not an assertion that the field stays static during propagation.

The coordinate calculation fixes the scaled lateral label. The measured incoming impact b is a separate positive physical input. No identification of a grid label with an observer's measured distance is assumed. No evolving cosmological correction is estimated.

## Exact status of the detector theorem

[`exactChange`](Checks/RefinedFlight.lean#L344) applies the original two-cut identity. The receiver spans become m times as large in labels. The factor h in the new secants cancels the source derivative's 1/h exactly. The result uses the original four-plane projection P with the new data pulled back to the base labels.

    change in scaled turn = (b/μ) P(changes)

At each receiver, changes is the additional signed moment minus the old center times additional signed energy, divided by the updated energy. All returns are retained.

[`lateCriterion`](Checks/RefinedFlight.lean#L357) proves an equivalence, **not** unconditional late control. For the pointlike family the missing argument is still to show positive cumulative energy at all four receivers at both sufficiently late cuts, and that the absolute projected change above becomes arbitrarily small after refinement. Neither follows from a launch discontinuity. The proved obstruction concerns preserving a continuous physical wave. It does not prove that the shrinking pulse fails to settle or that the profile-normalized coefficient differs from four.

## Verification

Standalone consumer checks against the existing working tree at 284352eb7b57443b422104886e9e9c8839aa8028. Uses the manifest-pinned Maxwell revision 8ba1c40fa36fa88d01a8c658680f2f33d920c64f, Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d and Metric baecb6ed73140d018e817291b609d29e85c48594. Local discovery and the cached public snapshot were available. No live public refresh, simulation, or new dependency.

From the built project, compile the existing standalone handoff before checking its consumer.

```powershell
New-Item -ItemType Directory -Force .lake/build/lib/lean/Checks
lake --old env lean -o .lake/build/lib/lean/Checks/FlightAudit.olean Checks/FlightAudit.lean
lake --old env lean Checks/RefinedFlight.lean
```
