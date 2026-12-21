# Stage 14j · Can C19 recover the coefficient 4?

**The two-mode optical calculation cannot reach 4 at the same clock strength. The complete outgoing light pulse remains undecided.** The early lattice signal is inward, but it fades too quickly with offset to produce the leading term on its own. The later response now has an exact mathematical test.

Local extension of [the V1 source](https://github.com/gpartin/LeanLensingDerivation/tree/81c0e1e4f1a1fe92a24b5b2f91aacdd0207a7d90). These results are separate from the finite-time submission in [LeanPool #1407](https://github.com/LeanPool/lean-pool/pull/1407). All five modules use analytical proofs. The derivation uses no fitted coefficient, assumed photon force, geodesic law or simulation.

## 1. Match the strength before comparing the angles

For an isolated static point mass, the weak-field prediction of general relativity has leading magnitude 4GM/(c²b). Here G is Newton's constant, M is the mass, c is the speed of light and b is the perpendicular distance the incoming line would miss the source by. See [Gravitational Lensing, equation 7](https://lweb.cfa.harvard.edu/~loeb/Photos/a_l.pdf#page=2). The coefficient 4 is exact at this order. Stronger fields have further corrections.

In the [point-source calculation](LightDeflection/Point.lean), s is source strength. At large radius R the fractional clock reduction has leading weak term sμ/R. We compare sμ with GM/c² by matching that clock measurement. μ comes from the existing point solution, μ = 1/(4πχref), where χref is the unperturbed magnitude of χ. This comparison does not independently calibrate a laboratory mass or the gravitational coupling measured from the motion of a massive test body.

Positive angles point away from the source. The target in these units is **−4** after dividing the signed angle by sμ/b. The 4 enters only as a comparison. In particular, a negative reading at one finite offset establishes neither the inverse-distance law nor its coefficient.

## 2. The optical modes cannot be combined to get 4

The χ clock and the spatial response from [Metric](https://github.com/gpartin/LeanMetricDerivation/tree/baecb6ed73140d018e817291b609d29e85c48594/LeanMetric) are already used in the optical index. Counting another copy of the clock slowdown would change the model.

Use x = |χ|²/361 and z = |Ψ|²/361 for the two background field densities. In this section z is a density. The occupied case has x,z > 0. The launch is a separate Maxwell preparation. As the fields respond outside the source, A is held fixed and

    z = A − 3(x−1)⁵,        k = 15(x−1)⁴ = −dz/dx.
    (f−1)(f−x) − zf = 0,    f > 1,    slower squared speed = x/f.

The larger squared speed f and the smaller one describe two different ways the coupled fields can carry a disturbance. Their product is x. The prepared rotating background selects the reference values. Its balance is used at the reference point only. Differentiating the exterior law gives

    Δ = 2f−1−x−z,            Δ f′ = f−1−kf.
    η = xf′/f,              ηslow = 1−η.

η measures how strongly the fast optical index responds to the fractional clock change. [Phase](LightDeflection/Phase.lean) gives the geometric factor by integrating along the incoming line. With endpoints at longitudinal coordinates −L and L,

    ∂θ/∂s at s=0 = −2η (μ/b) L/√(L²+b²).

As the endpoints recede the last fraction tends to one. Reaching −4 on a single branch would require an index response of 2.

**Why changing the ambient preparation cannot do this within this family.** In [OpticalBound](LightDeflection/OpticalBound.lean), the rotating balance gives 3z(1−k) = (2/5)k(1+4x). This implies k < 1, x < 2 and 9xk² < 4z. The root separation obeys Δ² = (1−x+z)² + 4xz, hence Δ > 3xk. Substitution into the derivative bounds the two responses. For any slow fraction w between zero and one,

    −1/3 < η < 1,
    C = −2[(1−w)η + w(1−η)],
    −8/3 < C < 2.

This bound covers every positive reference satisfying the stated algebraic balance with this exterior response. The distant-angle comparison assumes the stated inverse-radius clock profile. Existence of a global point solution at every reference has not been established.

For the actual pinned Gravity reference, χref = 15.130466. [The existing mode calculation](LENSING.md) gives tighter values.

| Readout | Signed coefficient |
| --- | ---: |
| Fast mode | about +0.02975 |
| Slow mode | about −2.02975 |
| Both resolved pulses in the lossless normal-entry model | about −0.75376 |
| GR benchmark | −4 |

Even the most favorable normalized weighting misses the target by more than 1.97024. Solving for the fraction that would be needed gives 1.95 < w < 1.96. This would require giving the slow mode over 195% of the signal and the fast mode a negative weight.

[Switching](LightDeflection/Switching.lean) checks a further possibility. Let s, b and L change together with sμ/b → 0 and b/L → 0, all positive. The normalized angle of each linearized phase tends to its own coefficient. Any sequence of nonnegative normalized angular weights eventually gives a value above −2.02976, even when the weights have no limit. This statement concerns the angle computed from the first-order phase. It supplies no uniform approximation theorem for a nonlinear wave. Coherent interference and continuing transfer between modes are outside this averaging rule.

## 3. What the original lattice update actually tells us

[NativeFalloff](LightDeflection/NativeFalloff.lean) returns to the finite Maxwell launch, the C19 point kernel and the paired routes in the first two updates. The foremost arrival is straight. The next reading favors the source for the isolated tip at lateral offset at least two and sufficiently small positive source strength. What happens when we move the launch farther away?

For any fixed shift u, |j| K(j+u) tends to 1/(4π) as the lattice site j goes to infinity. K is the same C19 kernel as in the point derivation. Each paired route reads the same leading term at both sides. The sideways meter subtracts them. Their common term cancels.

For propagation parallel to (0,1,1), the coordinate impact distance is b = √(j₀²+(j₁−j₂)²/2). The meter compares sideways and forward projections with equal axis lengths. For j₀ = 0 the sideways direction lies along the impact vector. In general it measures only one transverse component. The coordinate distance labels launches and makes no assumption that a lattice step equals a physical metre.

    θearly = arctan(sideways contrast / forward contrast),
    lim as b → ∞ of (b/μ) ∂θearly/∂s at s=0 = 0.

The screen is tied to the launch. A short measurement can miss bending accumulated over a long flight. This cancellation gives no all-time zero result.

## 4. An exact test for the rest of the pulse

[FullCoefficient](LightDeflection/FullCoefficient.lean) uses the two-site launch and the same six-site detector. Each term in the work involves a force F and a centered displacement V for χ or Ψ. Subscript 0 means the same launch with zero source. A δ denotes the change caused by switching on the source. The dot denotes the real inner product.

    δ(F·V) = δF·V₀ + F₀·δV + δF·δV.

Reusing [the quadratic bound](LightDeflection/WeakBound.lean), the last term divided by s tends to zero at each fixed time cutoff. Let P_N be the first variation of the sum of the first two terms over N updates after the early window. Let m be the positive magnitude of the early inward sideways derivative, S the source-off total forward contrast and P the limit of P_N. The screen angle is the arctangent of the ratio of the accumulated contrasts.

    ∂θscreen/∂s at s=0 = (P−m)/S.
    ∂θscreen/∂s at s=0 = −4μ/b   ⇔   P = m − 4μS/b.

The second line is a test at fixed b. The leading coefficient requires only an asymptotic equality. If S tends to a positive S∞ and the specified tails are controlled, then for any signed coefficient C,

    (b/μ) ∂θscreen/∂s → C   ⇔   b P → C μ S∞.

The early part has bm → 0. **The entire leading term must therefore come from the late work.** At the benchmark this requires bP → −4μS∞. The proof does not assume this value for P.

The [Tail conditions](LightDeflection/Complete.lean) require summable bounds on both individual detector increments and their source difference quotients near zero, for each channel at each offset. S must be positive. These hypotheses justify differentiating the time sum. The calculation takes the weak derivative at fixed cutoff, extends the cutoff, then increases impact. No uniform interchange of these limits has been assumed.

## 5. How large must the changes be?

[InteractionFloor](LightDeflection/InteractionFloor.lean) uses the existing [cross-term estimate](LightDeflection/AllTimes.lean). Let Q_N be the limit of the weighted squared-change penalty divided by s² at fixed cutoff. R_N is the corresponding reference budget for the unchanged forces and displacements. Both are defined from the original link measurements.

    P_N² ≤ 4 Q_N R_N.

For coefficient −4, every threshold strictly below 4μ²S∞² must eventually be exceeded by b² Q_N R_N at all sufficiently large offsets and then sufficiently long windows. The window may depend on the offset. Large changes alone cannot establish a sign, since different links can cancel.

## What remains

1. Derive the late signed response and forward transmission for the actual launch. Prove the tail bounds or replace them with a direct argument controlling the two limits.
2. Place the launch and receiver far upstream and downstream of the lens, track all transmitted energy across a growing aperture and distinguish outgoing radiation from reflected or stored energy. The six-site instrument samples a local component.
3. Show how the calibrated far-field angle relates to the independently measured gravitational mass and the χ-regulated ruler. Only then can the physical deflection be compared to the point-mass benchmark.

Run `python verify.py` for the compiled Lean audit and `python check_pins.py` for the dependency revisions.
