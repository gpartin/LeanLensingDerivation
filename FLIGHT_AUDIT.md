# Does recording longer change the bend?

[Checked Lean handoff](Checks/FlightAudit.lean) · [Existing cancellation](BOND_CANCELLATION.md)

A receiver can register another reflection without changing the final direction. What matters is how much the incoming slope **minus** the outgoing slope changes. Proving every individual receiver settles or becomes exactly dark would demand more than this test.

## Measurement identities

| Required output | Input it consumes | Audit |
| --- | --- | --- |
| Profile-normalized coefficient | Large-impact limit of the complete optical response at fixed impact b | Open. Compare with 4 only after deriving the value. |
| Complete response at b | Fixed-duration refinement limits and an estimate for extending the recording | [`sharp`](Checks/FlightAudit.lean#L84) checks the exact handoff. Its hypotheses remain to be supplied for the actual family. |
| Change when a recording is extended | Only the added crossings, the old transverse center and the final energy at each plane | [`twoCuts`](Checks/FlightAudit.lean#L45) and [`lateEq`](Checks/FlightAudit.lean#L73) verified. No infinite sum. |
| Single finite turn | One [flight](LightDeflection/PulseFlyby.lean#L12), positive control energies, signed transverse moment derivatives | [`derivative`](LightDeflection/PulseFlyby.lean#L62) gives the matched angle derivative. [`fieldLaw`](LightDeflection/PulseFlyby.lean#L157) identifies its field expression for the launch. |

## Measurement parameters

For each positive impact parameter b, the arguments of `LateControl f cut h b` describe one physical family.

| Argument | Lean type | Required interpretation |
| --- | --- | --- |
| `f` | `ℕ → PulseFlyby.Flight` | One flight per mesh n. Supply launch site jₙ, `(f n).run = Modes.setup jₙ`, `(f n).b = lateral jₙ`, the upstream launch and the two ordered incoming and two ordered outgoing planes. Keep the same flight, interface and control for both stopping times. |
| `cut` | `ℕ → ℝ → ℕ` | Map physical time T to the update count on mesh n. Use the measured clock. This map must be monotone and represent the requested duration. Increasing duration must extend the experiment. |
| `h` | `ℕ → ℝ` | Positive mesh spacing tending to zero in the radial convention of [`continuum_point`](https://github.com/gpartin/LeanGravityDerivation/blob/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d/LeanGravityDerivation/Stage2/PointSource.lean). The lattice source is σ/hₙ. |
| `b` | `ℝ` | The measured incoming miss distance held fixed through refinement and passage, in the same length convention as [μ](LightDeflection/Point.lean#L8). |

**Critical input check.** `Flight` enforces plane ordering, positive lateral label and launch-mask symmetry. It does not certify a mesh family. Bind the actual geometry when instantiating this theorem. Record how the launch and plane locations approach fixed physical positions, how the clock sets the cuts and how the incident signal is identified. Do not quantify over arbitrary arrays or choose a convenient family after seeing the answer. A constant cut could make the change identically zero without completing a passage.

The [launch](LightDeflection/LaunchScores.lean#L7) uses two sites and a fixed phase increment. It does not by itself prove that refinement preserves the same physical pulse or that the measured carrier is escaping Maxwell radiation. Do not enlarge the launch to fit the observation time. The [fixed-launch warning](RETURN_PASSAGE.md) explains why.

## What Lean already hands us

At receiver t let Eₜ(N) be the signed cumulative control energy, Qₜ(N) the transverse moment derivative and zₜ(N) = Qₜ(N)/Eₜ(N). For a recording extended from N to M ≥ N, let P be the incoming secant minus the outgoing secant on the four planes.

    qₜ(k) = Passage.turnKick at update k
    eₜ(k) = Passage.power at update k
    Dₜ    = Σ[N ≤ k < M] (qₜ(k) − zₜ(N) eₜ(k)) / Eₜ(M)
    turn(M) − turn(N) = P(D)
    scaled(M) − scaled(N) = (b/μ) P(D) / hₙ

The denominator divides the entire sum. [`lateShiftLaw`](LightDeflection/PassageRules.lean#L284) already gives the one-plane identity. The four-plane check uses the old center and each plane's **updated** denominator. It requires positive energies at the two endpoints. No intermediate positivity or fixed screen is assumed. The crossing definitions use the causal support of the corresponding update.

The [first compiled application](Checks/FlightAudit.lean#L19) connects `BondCancellation.timeMoment` to Qₜ directly on a flight. Both the final-layer term and first force moment remain inside the derivative. The [second](Checks/FlightAudit.lean#L33) checks the factor 1/hₙ by the chain rule. It assumes the chosen source coordinates. It cannot certify the ruler or clock.

## Late-window condition

At fixed b, the late-window condition means that for every ε > 0 there is T₀ > 0 such that for every fixed pair U ≥ T ≥ T₀ and all sufficiently fine meshes n,

    N = cut n T ≤ M = cut n U
    measurable (f n) N  and  measurable (f n) M
    |(b/μ) P(D) / hₙ| < ε.

The mesh threshold may depend on both physical times. First take the weak derivative on each finite record, then refine at those fixed times, then complete the encounter, then vary b. The estimate must come from the evolved fields. Do not supply the desired angle, a converged turn, a fitted speed or absolute summability as premises. Use the signed combination before bounding it. A witness that only controls consecutive updates is insufficient because small changes may accumulate.

**Why this test is economical.** For monotone cuts and an eventual fixed-time refinement limit y(T) of the scaled response, Lean proves `LateControl` **if and only if** the four late readings are eventually usable after refinement and y(T) tends to some finite L as T grows. This proves the test is exact under those hypotheses. It does not establish y(T), L, the escaped-signal identification or the large-b limit. Even L = 0 would pass the stability test.

## Risks that affect the conclusion

* **Critical — zero or misleading denominators.** Lean division by zero returns zero. An expression for `turn` alone cannot certify detection. Positive net crossings also require a physical argument identifying the same escaping light, including returns and conversion.
* **High — dropping the endpoint.** [`nonzeroBoundary`](LightDeflection/BondCancellation.lean#L190) gives a real early reading when the exterior bond contribution to the force sum is zero. Retain storage and cutoff times skew together with the force sum. The direct extension formula avoids proving that these terms vanish separately.
* **High — units and limit order.** The integer lateral label is not the measured b. Depth and lateral coordinates are i₁+i₂ and i₁−i₂. With i₀ = 0 the Euclidean transverse displacement per unit of lateral label is h/√2 before any observer conversion. Justify the conversion once. Do not multiply by an extra mesh factor or take a fixed-mesh infinite-time limit first.
* **High — overclaiming.** Radiation and ruler corrections are local. Uncontrolled errors limit the conclusion to the reference profile.

Local audit of LeanLensingDerivation at 284352eb7b57443b422104886e9e9c8839aa8028 plus working files, v40.5 / V3.7. Discovery covered 24 local checkouts and the cached public snapshot. Newer public work was not verified. The separate consumer check runs with `lake --old env lean Checks/FlightAudit.lean`. No simulations or new dependencies.
