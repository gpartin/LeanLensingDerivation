# Stage 14u · Can the upstream pulse keep its inward reading?

Use the depth −2 launch, angle π/3, impact coordinate 2 and planes 2 and 4 from [Stage 14t](FULL_APERTURE.md). The inward reading survives through update 34. At update 35 the near plane loses positive contrast. The four-bound proof route fails permanently for this launch. The direction of the escaping wave remains open.

[Stage 14v](CARRIER_PASSAGE.md) follows the launched polarization separately. That removes the negative denominators in the tested window, while leaving a reversal of the net response.

## What the detectors see

Imagine placing two counters across the path. Each counts forward work on every crossing link. Repeat the measurement with the launch removed and subtract that reading. A negative difference means the counter recorded **less forward work with the launch** than without it. It does not give the direction of a ray. A negative denominator would turn a deficit into a purported center of light.

Write F for accumulated forward work after subtraction at zero source strength. Write Z for the right derivative of the corresponding sideways moment, which weights each crossing by its distance to the side of the launch axis. The weak-source response is (Z₄/F₄ − Z₂/F₂)/2 when both F values are positive. A negative response means inward. The detector counts repeated crossings and work in the surrounding fields too.

| Cutoff | F₂ | Z₂ | F₄ | Z₄ |
| ---: | ---: | ---: | ---: | ---: |
| 26 | +0.122085 | −0.002673 | +0.060308 | −0.005024 |
| 34 | +0.122085 | −0.002673 | +0.060308 | −0.005024 |
| 35 | −3.164220 | −0.108989 | +0.060308 | −0.005024 |
| 49 | −252.545372 | −11.640322 | +0.060308 | −0.005024 |
| 50 | −291.029468 | −13.085732 | −1.406227 | −0.024317 |

Entries are approximate within 0.000001. The response lies between −0.030702 and −0.030701 at cutoffs 26 and 34. The checker verifies a negative response at every integer cutoff 18 through 34. F₂ is negative at every cutoff 35 through 50. F₄ stays positive from 26 through 49 and turns negative at 50. No positive-weight center comparison is available for those last 16 cutoffs.

## How the absolute bounds fail

The four hypotheses in [sufficient](LightDeflection/ApertureMargin.lean) are sufficient for a response below −0.006 **given** symmetry and two positive, controlled passages. The first two constrain final values. A temporary excursion cannot refute either limit. The last two bound sums of nonnegative terms, so one large term suffices to rule a bound out.

For any admissible control B, take the right limit of the difference quotient of a single update. The right derivative exists by [forwardRight](LightDeflection/ForwardAperture.lean), including ties at zero work. It follows that

    |Z(n+1) − Z(n)| ≤ B(n) ≤ ∑ⱼ B(j+26)     for n ≥ 26.

[armFloor](LightDeflection/ApertureTail.lean) proves this before assuming positive transmission. The transition 34 → 35 is index 34, nine updates past the cutoff. Its magnitude exceeds 0.106, versus 0.00066 allowed for the entire near tail. Even if later updates reverse it exactly, the absolute sum still contains this term. [interrupted](LightDeflection/ApertureTail.lean) extends loss of positive contrast to all sufficiently small positive source strengths. It does not specify how small.

The far transition 49 → 50 alone has magnitude above 0.019292. [PassageBlock](LightDeflection/PassageBlock.lean) also bounds the whole near tail from below by the absolute **net change** from 26 through 50, using telescoping and the triangle inequality. This estimate already allows cancellation within those 24 updates.

| Stage 14t requirement | Stage 14u result |
| --- | --- |
| P₂ ≥ F₂(26) − 0.030 | Open. Would require a subsequent increase above 291.121 relative to cutoff 50. |
| P₄ ≤ F₄(26) + 0.015 | Open. At 50 the upper bound alone is easy to meet. Required positive final transmission would need recovery above 1.406. |
| Near absolute control ≤ 0.00066 | Impossible under the finite bounds. Every admissible control exceeds 13.083 in its tail from 26. |
| Far absolute control ≤ 0.00125 | Impossible under the finite bounds. Update 50 exceeds 15 times this allowance. |

In particular, 50 is a witness cutoff. There is no claim that all work has crossed either plane by then.

## A signed route to the final response

[SignedPassage](LightDeflection/SignedPassage.lean) reuses the existing passage assumptions. Let P₂ and P₄ denote the final positive powers. For any cutoff N set

    D(N) = Z₂(N) P₄ − Z₄(N) P₂.

The final weak-source response is strictly inward if and only if

    ∑_{n≥N} [D(n+1) − D(n)] > −D(N).

The proof splits both convergent series at N and uses positive final powers to compare the two ratios. It never divides by F(N). This permits cancellations, with no small absolute budget. It still requires convergence, positive final powers and control for exchanging the right derivative with the infinite sum. This equivalence does not prove its own inequality. Before interpreting any limit as lensing, isolate the escaping part from the background disturbance, returns and storage. See [V2](V2.md).

## Checks and boundary of the evidence

The finite numbers are external integer interval enclosures. Lean verifies the implications given those inequalities. Neither the evaluator nor its identification with this launch has been formalized in Lean.

Run from the project root with Python, Rust and the pinned Lean environment. The extended calculation can take several minutes and several GB of RAM.

```text
python -B -X utf8 analysis/check_wide.py
python -B -X utf8 analysis/check_aperture.py
python -B -X utf8 analysis/check_tail.py
python -X utf8 check_pins.py
python -X utf8 verify.py
```

The [extended check](analysis/check_tail.py) uses the same [Taylor expressions](analysis/aperture.rs) as Stage 14t. It carries the constant and linear coefficients modulo s², including the point-source term. No finite source run, fitted curve or simulated trajectory enters the check. The blank and the exterior of the launch cones have only axial components. Their wedge is zero, so those terms simplify exactly. On the two cuts the link endpoints occupy relative depths 2 through 7. Add one C19 shell for each preceding substitution, giving coordinate radius at most 102, at most 104 after the source shift. The sorted smallest absolute coordinate is at most ⌊(204+2)/3⌋ = 68. The input table covers 69.

The [Green enclosure](OUTWARD_TAIL.md) uses order 444, 192 fractional bits for input preparation, [160 for the field algebra](analysis/wide.rs) and outward rounding to 100 fractional bits for reporting. The same exact sign-bracket checks certify the polynomial roots. The test checks the signed fixed-point operations against Python integers and retains the Stage 14t checks of symmetry and forward = net + return. These checks do not bound unexamined times.
