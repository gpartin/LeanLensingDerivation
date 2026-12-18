# Stage 14t · Where does the transmitted work go?

**The six-site reversal does not settle the transmitted direction.** At update 22 in the original preparation the six-site cumulative response is outward. A detector covering every crossing of planes 4 and 6 gives an inward response. Planes 3 and 5 give an outward net response at that same cutoff. Consequently neither the local sign nor a single nearby pair determines an outgoing angle.

The two detectors are asking different questions. The six-site instrument adds up how much work one field component does sideways in one small region. The plane measurement finds where the pulse changes the work passing through each of two large surfaces. It compares the two centers. The aperture is complete in space at each stated cutoff. A pulse can still arrive later or come back.

[All signs and bounds](APERTURE_TABLES.md) · [Earlier local reversal](OUTWARD_TAIL.md) · [Plane geometry](FLYBY.md) · [Full-passage requirements](TRANSMISSION.md)

## What the calculation found

The launch has transverse amplitude 1, bias √360, phase π/3, lateral offset 2, and two sites. Its tip is (0,1−m,−1−m), at depth −2m. I kept the original depth 0 as a control and added depths −2 and −6. The source is at the origin. Plane t means depth t−½. Negative is inward. These are slopes per unit source strength at zero from the positive side. They are not measured angles or multiples of the Einstein coefficient.

| Launch depth | Cutoff | Planes | Net slope | Forward slope |
| ---: | ---: | --- | ---: | ---: |
| 0 | 22 | 3 to 5 | +0.00667 | No positive contrast on plane 3 |
| 0 | 22 | 4 to 6 | −0.00585 | −0.01082 |
| −2 | 22 | 2 to 4 | −0.01576 | −0.03070 |
| −2 | 26 | 2 to 4 | −0.01449 | −0.03070 |
| −2 | 26 | 4 to 5 | −0.0280 | +0.00169 to +0.00210 |
| −6 | 26 | 2 through 8 | No resolved pair | No positive contrast |

For the first two launches at equal propagation distances (4 to 6 and 2 to 4), both measures are strictly inward at **each integer cutoff 18 through 26**. These pairs were examined alongside all pairs of planes 2 through 8. This finite agreement does not establish a limiting sign. For the depth −2 launch at cutoff 26, all six usable net pairs are inward, while five of the six usable forward pairs are inward. Forward selection changes the sign on the sixth. For depth −6, even the positive crossing sum can be smaller than the matching background. That difference cannot serve as a positive pulse weight.

## What changed in the measurement

Reuse the existing launch, source, blank and [current](LightDeflection/Current.lean). At each tick and link sum the current over components **before** choosing its sign. Write J for this sum. Use J for net work, max(J,0) for forward crossings and max(−J,0) for returns. Select separately in the lit and blank histories at identical source strength, then subtract the blank. Forward = net + return, including after subtraction. A negative contrast is possible even when both raw positive parts are nonnegative.

For each plane, sum these differences over every crossing link and tick. Call the sum F and the sum weighted by the lateral midpoint arm M. Account for diagonal links skipping a layer. Mirror symmetry gives M(0) = 0. When F(0) > 0 the derivative of the center is M′₊(0)/F(0). The reported response is

    [ M′₊(v)/F(v) − M′₊(u)/F(u) ] / (v−u).

Here u and v label the planes and F is evaluated with the source off. This secant has the same sign as its arctangent. The angle and secant also have equal derivatives at zero deflection. Repeated crossings and changes to the surrounding medium remain in these records. Subtraction does not isolate freely escaping radiation. The [slab identity](LightDeflection/FlightBalance.lean) explains why storage and unequal transmitted totals matter.

### Lean proof map

The namespace is `LightDeflection.Dynamic.Flyby.Aperture`.

* [RightStream](LightDeflection/RightStream.lean) and [ForwardAperture](LightDeflection/ForwardAperture.lean) derive the finite one-sided derivative from the earlier smooth native feeds. For a link with value x and slope d, its forward slope is d if x > 0, zero if x < 0 and max(d,0) if x = 0. This handles the corner in the positive-part function. The return derivative follows from the existing gross split.
* [FiniteHeading](LightDeflection/FiniteHeading.lean) reuses source-off centering for both instruments. It proves the secant limit and the sign for sufficiently weak positive sources given positive fluxes and the corresponding cross-product inequality. It needs no infinite-time hypotheses.
* [RightCompletion](LightDeflection/RightCompletion.lean) and [ForwardPassage](LightDeflection/ForwardPassage.lean) justify the full forward measurement **conditionally**. They allow conditional convergence of the source-off sum. A summable common bound on the right-hand source difference quotients of the increments controls the response. The missing derivative beyond any cutoff is bounded by the corresponding remaining sum. The earlier two-sided smooth-return hypothesis is unnecessary here.
* [ApertureMargin](LightDeflection/ApertureMargin.lean) gives one quantitative sufficient test for planes 2 and 4. The assumptions are explicit. The numerical premises come from a separate interval calculation outside Lean.

## A test for the rest of the pulse

For depth −2 at cutoff 26 the forward F values are approximately 0.122085 and 0.060308, with moment slopes approximately −0.00267348 and −0.00502376. Assume the convergence, positivity and summable bounds of PassageRight. These additional tolerances suffice for a full forward secant response below **−0.006**.

| Quantity after cutoff 26 | Plane 2 | Plane 4 |
| --- | --- | --- |
| Source-off forward contrast | Falls by at most 0.030 | Rises by at most 0.015 |
| Sum of remaining moment difference-quotient bounds | ≤ 0.00066 | ≤ 0.00125 |

The first row restricts only adverse changes. [Stage 14u](UPSTREAM_PASSAGE.md) tests these sufficient tolerances for this launch. The two absolute moment budgets fail under the finite enclosures. The final power inequalities remain open.

## Verification and scope

Run from the project root with Python 3.10+, rustc and the pinned Lean environment.

```text
python -B -X utf8 analysis/check_aperture.py
python -X utf8 check_pins.py
python -X utf8 verify.py
```

[Inputs](analysis/aperture_inputs.py) use the [Stage 14s Green enclosure](OUTWARD_TAIL.md) at Gauss order 256. The upstream cases include the normalized point-source term 12·δ₀/R in the population derivative. Restricting to a mirror-odd kernel before checking the link signs could lose information at zero-current links. The computation therefore keeps the full derivative. Translating the tip changes the common phase of the transverse launch. The code removes that phase by a constant common rotation of component 0 of both fields. The native wedge is multiplied by the same phase and all real work pairings are invariant. The background is axial.

[Integer interval expressions](analysis/aperture.rs) use pairs of values and derivatives, with s² set to zero. There is no finite-strength simulation, fitted trajectory, or finite-box boundary. The two active components are 0 and 2. Component 1 vanishes identically by the wedge and adjoint formulas. The χ relaxation is evaluated as 3y(y/361)⁴, y = |χ|²−361. The native time factor is 1/361. Endpoint arithmetic uses denominator 2¹⁰⁰ and checked integer operations. Products split endpoints into base 2⁵⁰ limbs with a floor and a one-unit upper allowance. When a current interval includes zero, the forward slope is enclosed by the hull of zero and the signed slope interval. Ratios use exact rational endpoints and require strictly positive lower denominators.

For cutoff N the [existing coverage theorem](LightDeflection/Flight.lean) allows the downstream endpoint to be restricted to N+1 shells around the two tips. Each step has maximum coordinate change one and absolute coordinate sum at most two. The code uses those two bounds as a covering set, then adds a predecessor shell for every polynomial composition. Reflection of coordinate 0 supplies equal contributions. The aperture therefore omits no nonzero crossing at the stated cutoffs. The [checker](analysis/check_aperture.py) requires zero source-off moments, agreement of forward with net plus return, source-off translation consistency, recovery of the earlier local reversal and the stated sign and tolerance premises.

**Proof boundary.** Lean proves the analytic implications. The integer enclosures and their correspondence to the Lean inputs have not been verified inside the Lean kernel. The known measurements do not establish a unique physical angle, a far-field limit or agreement with Einstein.
