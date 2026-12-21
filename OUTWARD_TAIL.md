# Stage 14s · The accumulated screen reading reverses at update 22

**Follow-up.** [Stage 14t](FULL_APERTURE.md) compares the six-site reading against all-component plane crossings at the same cutoff.

**The inward sign fails the every-cutoff test for the Stage 14r example.** Individual readings turn outward at update 19. The total stays inward through 21 and turns outward at 22. A finite reversal suffices to rule out `persistentSide` for sufficiently weak positive sources, subject to the independently calculated inequalities below. The final direction of the transmitted pulse remains undetermined.

Use exactly the [Stage 14r preparation](SIGNED_RESPONSE.md) with tip (0,1,−1), offset two, phase π/3 and component 0 on six fixed sites. Divide every source derivative by X, the positive magnitude of the early derivative (about 4.68 × 10⁻¹⁰). Negative means inward. The ratios below are neither angles nor fractions of total energy.

| Update | Reading / X | Running total / X |
| ---: | ---: | ---: |
| 14 | (−17753, −17752) | (−58060, −58059) |
| 15 | (−34881, −34880) | (−92941, −92940) |
| 16 | (−66806, −66805) | (−159746, −159745) |
| 17 | (−70932, −70931) | (−230677, −230676) |
| 18 | (−16126, −16125) | (−246803, −246802) |
| 19 | (50143, 50144) | (−196659, −196658) |
| 20 | (55383, 55384) | (−141275, −141274) |
| 21 | (136783, 136784) | (−4492, −4491) |
| 22 | (627946, 627947) | (623454, 623455) |

The outward work at 19–20 already exceeds the advantage at 14. Credit the additional inward work at 15–18. The next three positive contributions total between 242311 X and 242312 X, still within that larger reserve. The next four total between 870257 X and 870258 X. All four are positive, so the signed sum agrees. This gives a **lower bound** on all positive work after 18 at derivative level. No upper bound small enough to protect that reserve exists. There is no exchange of infinite-time and weak-source limits.

## Proof map

Write rₙ for the derivative at update n+3 and A_K for the accumulated derivative at cutoff K+2. The [previous signed limit](LightDeflection/SignedResponse.lean) gives A_K = −X + Σ_{n<K} rₙ.

    A_(K+N) = A_K + Σ_{i<N} r_(K+i)
             ≤ A_K + Σ_{i<N} max(r_(K+i), 0).

* [OutwardBlock](LightDeflection/OutwardBlock.lean) derives the positive-part limit from the existing response limits. A strict fit inside the reserve covers all intermediate cutoffs on one source interval. Overspending alone could miss offsetting negative increments.
* [CutoffCrossing](LightDeflection/CutoffCrossing.lean) checks both comparisons at K = 16. The explicit FourBounds premises use the reserve at 18 and four individual intervals at 19–22. They imply the conservative bound 623452 X < A₂₀ < 623457 X. Given the earlier negative prefix through 18, firstCrossing reuses finiteSigns and reversal for one common interval of positive strengths with every cutoff 2–21 inward and 22 outward.
* [ReserveFailure](LightDeflection/ReserveFailure.lean) shows that every valid upper estimate from an earlier cutoff must exceed the reserve by 22. This includes source-dependent row choices. If the total eventually converges to a negative value, the signed work after 22 must eventually be more inward than the whole positive surplus at 22.

**Verification boundary.** Lean verifies the implications. The Fourier enclosure and translation of the field equations into integer intervals are separate from the Lean kernel. The result supplies no explicit strength threshold or all-pulse claim. A final integrated sign, convergence, and a far-field angle are separate questions.

## Reproduction

Run from the repository root with Python 3.10+ and the pinned Lean environment.

```text
python -B analysis/outward_tail.py
python -B analysis/signed_response.py 32 --third
python -X utf8 check_pins.py
python -X utf8 verify.py
```

[The check](analysis/outward_tail.py) reuses the [differentiated stencil](analysis/signed_response.py). It composes the finite two-layer formulas on pairs of constant and linear coefficients modulo s². No finite-strength simulation is used. Reflection of the first coordinate preserves both coefficients. Swapping y and z preserves the constant and negates the odd derivative. These properties hold at preparation and commute with the stencil.

The code checks both the early margin and third reading against earlier identities. From 4 to 22 it intersects the gathered force expression with the original [oriented link feeds](LightDeflection/Current.lean) using the centered difference of neighboring layers. They share the differentiated fields. Each requested mirror difference must overlap the old polynomial enclosure. The code checks the unit source and selected harmonic identities.

## Tighter bound on the same infinite Green kernel

[angular_bounds.py](analysis/angular_bounds.py) starts from the 6/L multiplier proved applicable in [Stage 14r](SIGNED_RESPONSE.md). Sort absolute Fourier indices k ≤ a ≤ b. Integrating the first angle analytically uses the geometric Fourier expansion of 1/(h−d cos q). For the other angles t, tv write B = cos t, C = cos(tv), h = 6−B−C−BC, d = 1+B+C, and

    D = √[(5−2B−2C−BC)(7−BC)],   R = d/(h+D).

The coefficient of order k in the first integral is 3 Rᵏ/(2D). On the two triangles covering [0,π]² use t = πu and 0 ≤ u,v ≤ 1. The resulting integrands are

    3t Rᵏ cos(a t) cos(b tv)/(2π D)

and the same with a,b exchanged. The Jacobian cancels the singularity.

### Quadrature error

Set F(z) = (1−cos z)/z² with F(0)=1/2. Write A = 3F(t)+(2+B)v²F(tv), H = 7−BC. Continue D as t√A√H and R as (√H−t√A)/(√H+t√A). Extend one variable at a time to the Bernstein ellipse of parameter 3/2 for [0,1], holding the other real. Its real range is [−1/24,25/24] and imaginary magnitude at most 5/24. Thus t and tv have real part in [−0.14,3.28] and imaginary magnitude below 0.66.

From F(z) = ∫₀¹(1−r)cos(rz) dr, |F| < 0.52 and |Im F| < 0.12. The real-axis minimum on this range exceeds 0.18 by the decreasing sinc on the positive half interval. The complex correction to its real part is bounded by (cosh(0.66)−1)/0.66²−1/2 < 0.02. When t is complex, Re A exceeds 0.35 using Re(2+B)>0 and |Im B| ≤ sinh(0.66). When v is complex and t real, Re(v²F(tv)) ≥ −0.52(Im v)² by the cosine formula. This also gives Re A > 0.35. In both cases |A| < 3.4, Re H > 5.46 and |H| < 8.54.

The principal square roots are analytic. The real part of √H+t√A exceeds √5.46−0.14√3.4−0.66√1.7 > 1.2. Therefore |R| ≤ 1+2√8.54/1.2 < 6. Each integrand is bounded by M = 2·6ᵏ·2^(a+b) since exp(0.66)<2. Chebyshev coefficients have magnitude at most 2M(2/3)^n by the Laurent coefficient bound. Truncation at degree 2N−1 costs at most 6M(2/3)^(2N). Positive normalized Gauss weights and exactness through this degree give error at most 12M(2/3)^(2N) per variable. The code allows 64M(2/3)^(2N) for both variables and triangles together, N = 192.

### Arithmetic checks

Floating-point cosine only seeds root searches. Integer Legendre recurrence brackets all N roots with disjoint sign changes. Recurrence rounding accumulates at most 3ᴺ raw units by induction. Markov's inequality and |Pₙ| ≤ 1 bound derivative magnitude by n² for the weight intervals. The normalized weights use (1−x²)/(N P_(N−1)(x))². Machin's formula uses alternating arctangent bounds. Cosine uses a Taylor remainder bounded by 4⁹⁶/96! and multiple angles use the product identity. Each three-factor product uses lower endpoints with a telescoping error from interval widths. The contraction uses arbitrary-size integers before outward rounding.
