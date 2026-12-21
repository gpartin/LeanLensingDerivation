# Stage 14L · Does a transmitted pulse retain an angle?

**A positive component of the signal crosses every downstream plane. The signed measurement of the entire pulse is harder.** We prove that the earliest possible all-component reading changes sign with detector position, then derive conditions for positive complete transmission and a formula for the far downstream coefficient. We do not establish that the full launch meets these conditions or that the coefficient equals four.

[Previous stage and detector definitions](FLYBY.md) · [Clock and weak-field normalization](EINSTEIN_COEFFICIENT.md)

## 1. Which positivity can the equations actually guarantee?

The two-site Maxwell launch travels along (0,1,1). Its foremost site is j. Depth is d(i) = i₁+i₂. For each link the native update measures work from the forces and centered displacements of χ and Ψ. The full instrument sums all three components and subtracts the experiment with no launch at the **same** source strength s. This retains the response of the surrounding fields.

### A positive signal at any distance

[BrightPlane](LightDeflection/BrightPlane.lean) uses the finite propagation theorem, [firstDirection](LightDeflection/TipMeter.lean), and the fact that at the foremost transverse arrival only the diagonal link can contribute. The component-0 current on that link is strictly positive. For each integer detector t beyond the launch, choose the update n satisfying

    d(j) + 2n < t ≤ d(j) + 2(n+1).

At every later cutoff, the sum of the positive parts of component-0 currents crossing t is at least the positive work on that one link. This holds for the whole two-site launch family at sufficiently small |s|. The lower bound may depend on the plane. No tail assumption is required. The empty control has zero transverse current.

This proves that a signal reaches arbitrarily distant planes. That sum counts repeated crossings and discards negative ones. It does not certify a finite positive net total or establish positivity for the full forward detector, which sums components **before** selecting the sign.

### Why looking at the first all-component reading fails

The full measurement can respond one bond beyond the first occupied transverse site. The centered displacement at one end of a bond participates in the work attributed to both ends. [FirstPlane](LightDeflection/FirstPlane.lean) reduces the entire aperture at its outer support boundary to one link. [SignedFront](LightDeflection/SignedFront.lean) uses the existing exact arrival equations to follow the axial bias along that link.

Write N ≥ 1 for the number of updates and put the plane at t = d(j)+2(N+1). Let i be the site N+1 forward diagonal steps from j. The signed cumulative work at this plane through update count N is exactly

    Fedge(N,s) = (19−a)/2 · (2/361)^N · r(s,i) · Re(q^N).

Here a is the launch's axial χ bias. The blank vacuum has bias 19. The factor 2/361 is the diagonal transfer per update. The positive radius r(s,i) is the χ magnitude of the prepared gravitational history. The complex number q is the unit rotation of its clock in one update. Re takes the real part. All terms come from the native equations.

[ClockSigns](LightDeflection/ClockSigns.lean) proves that q⁴ has strictly negative real part and nonzero imaginary part. Three real projections x₀, x₁, x₂ taken four updates apart satisfy x₀+x₂ = 2 Re(q⁴) x₁. They cannot all vanish or all lie on the same side of zero. Consequently [FrontSigns](LightDeflection/FrontSigns.lean) proves the following for every N ≥ 1 and all sufficiently weak sources.

* Among the edge readings for N, N+4 and N+8, at least one is positive and one is negative. These are three different planes, each sampled at its own support boundary.
* Their magnitudes are bounded by 8(19−a)(2/361)^N at update count N. The sequence of first readings is absolutely summable **over distance**. This gives no time-summability theorem at a fixed detector.
* The lateral moment at this boundary is zero by [Stage 14k](LightDeflection/FlightCone.lean). The sign changes in the excess work are a clock effect. They do not by themselves show reflection or sideways bending.

### A transmission test for all later planes

[TransferChain](LightDeflection/TransferChain.lean) starts at one plane t. Compare neighboring planes one depth unit apart. Define Lₖ as the time-dependent work left in the layer between t+k and t+k+1 after subtracting the discrete energy remainder. Define Dₖ as the work's lateral first-moment change there. The exact [slab balance](LightDeflection/FlightBalance.lean) gives, at every cutoff,

    Fₖ₊₁ = Fₖ − Lₖ,       Mₖ₊₁ = Mₖ + Dₖ.

F is signed work and M is its lateral first moment. Dₖ includes both sideways transport and the lateral moment of what remains in the layer. F and M are indexed here relative to t.

The theorem `Chain.passage` derives passage for every downstream plane if the following estimates hold.

1. The inlet has summable time bounds on work and moment increments and their source difference quotients. Each layer has the corresponding bounds for Lₖ and Dₖ. These bounds can depend on the layer.
2. At zero source strength, the loss Lₖ is eventually at most cₖ for each layer, with cₖ nonnegative and summable over space.
3. At some finite cutoff the inlet work exceeds its possible remaining time correction plus the sum of the cₖ.

Under those conditions, every downstream source-off total has the same strictly positive lower bound F₀−Σcₖ. The time sums converge and the weak derivatives are justified at each plane. Positivity extends to a neighborhood of zero strength at each fixed plane. A common neighborhood for infinitely many detectors has not been shown.

An upper loss bound allows gain. [LayerGrowth](LightDeflection/LayerGrowth.lean) shows the totals either approach a finite positive F or diverge upward. If the same summable caps bound absolute losses, [finiteOutput](LightDeflection/ForwardLimit.lean) gives the first case and an exact formula for F from the inlet and summed losses.

## 2. How the sideways response accumulates

Take the source-strength derivative at s = 0. Write Zₖ for the derivative of the complete first moment at plane k. Let Jₖ be the time-summed derivative of Dₖ, the lateral transfer corrected for the work left in layer k.

    Zₖ₊₁ − Zₖ = Jₖ,
    Zₙ = Z₀ + Σₖ₌₀ⁿ⁻¹ Jₖ.

These are theorems about the native work sums. A layer contribution measures sideways transport across a depth interval. It is not a new gravitational force at that depth. Light that has already turned can keep moving sideways long after leaving the vicinity of the source.

If the average of the first n values of Jₖ tends to J, then Zₙ/n tends to J. This allows oscillating contributions. Reflection puts the source-off center on the incoming axis, so the center's derivative is Zₙ/Fₙ. If the complete net work tends to a finite F > 0, the center's derivative divided by propagation distance tends to **J/F**. See [LayerGrowth](LightDeflection/LayerGrowth.lean).

## 3. The deflection coefficient

In [CoefficientLaw](LightDeflection/CoefficientLaw.lean), take two downstream planes at indices m and n. Move both farther away with m/n approaching a fraction strictly below one. The finite launch and impact distance B stay fixed during this limit. The earlier source-off calibration fixes μ by the fractional clock reduction sμ/r at large radius r. In the aligned geometry B is the coordinate distance between the undeflected line and the origin. Both transverse and depth coordinates have the same scale.

Under the passage and spatial limits above, the coefficient of the net reading is

    Cnet = B J / (μ F).

Positive is outward. The weak point-mass benchmark is [4GM/(c²B), equation 7](https://lweb.cfa.harvard.edu/~loeb/Photos/a_l.pdf#page=2). Matching sμ to GM/c² by the far clock measurement makes the signed target −4. The theorem `fourIff` gives the exact test B J = −4μF. The proof has not supplied that equality.

**A zero test.** If Jₖ tends to zero, its spatial average also tends to zero. Under the chain conditions, `fadingZero` proves that the net coefficient is then zero, including the case of unbounded amplification. This conclusion concerns the layer response of the transmitted signal. Decay of the gravitational field alone does not imply that response decays.

### Forward crossings

The positive part of the total current must be selected on each link at each update, before subtracting the blank. [FlightReturn](LightDeflection/FlightReturn.lean) gives the identity Forward = Net + Return, where Return uses the magnitude of negative current and the same control subtraction. Repeated crossings remain possible.

Let R be the limiting source-off return contrast and K the limiting derivative of the return first moment divided by the plane index. Here K is a return measurement, unrelated to the background rotation constant. With the existing differentiability and convergence conditions for returns and F+R positive, [ForwardLimit](LightDeflection/ForwardLimit.lean) yields

    Cforward = B (J+K) / [μ (F+R)].

This is the forward-only version of the calculation. The target requires B(J+K) = −4μ(F+R). Neither correction may simply be dropped. The formula also explains why positivity in one transverse channel does not determine the sign of the complete angle.

## Remaining proof obligations

* Bound the time tails of the actual launch and establish a finite inlet margin and spatial loss bounds, or find a direct signed convergence argument. The proven exponential bound follows the moving front. It does not control later work on a fixed plane.
* Evaluate the spatial averages of the field response and the returns. No value of J, F, K or R has been inserted by hand.
* Take the independent far-upstream preparation limit, verify the impact dependence and separate repeated crossings from outgoing radiation. Physical comparison also needs the independent mass and χ-regulated ranging calibration discussed in Stage 14j.

The V1 submission is unchanged. Run `python verify.py` for the compiled proof audit and `python check_pins.py` for dependency revisions.
