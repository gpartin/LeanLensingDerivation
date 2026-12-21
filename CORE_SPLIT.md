# The matter center turns inward as the two core markers separate

[Initial deformation](CORE_ONSET.md) · [Launch and geometry](MIXED_ONSET.md) · [Lean](LightDeflection/CoreSplit.lean) · [Interval bounds](check_core_split.py) · [Gain check](check_core_gain.py)

**The matter intensity changes from an outward bias to an inward bias. The χ depression still leans outward. Their peaks separate even without the source.** The common peak used to identify the candidate core at the first response cannot define a trajectory through the next response.

## What moved?

The source-free control and weak-source launch use the same archived transverse wave, the same finite patch and their own populated exteriors. Compare each reading against its control at the same layer. The two input layers are 0 and 1. Layer 2 is the previous result. Layer 3 is the next response. Each claim below holds for all 53 independent starting phases, integer B ≥ 7 and sufficiently small positive source strength at fixed B and phase.

| Reading | Layer 2 | Layer 3 |
|---|---|---|
| Site of greatest transverse matter intensity | On axis | Same site, on axis |
| Site of greatest background-relative χ depression | Same site as matter | Confined to the eight original patch corners |
| Center of matter intensity | Outward | Inward |
| Center of χ depression | Outward | Outward |

The peak matter site is at x = −1 for start offsets 25 and 26 and x = 0 otherwise. At layer 3 each of the eight surrounding transverse sites has a deeper χ depression than the matter site, even in the control. Thus discarding the distant corners would still leave no joint local maximum there. The control's strongest corner exceeds every noncorner by more than 0.571 in regulator density units. This gap is a control bound. Continuity preserves strict ordering near zero without specifying a common source interval over B.

On the transverse 3 × 3 section through the matter peak, **all nine matter intensities increase** compared with the layer-3 control. On each of the three reflected pairs the inward sample increases more. The location of the strongest site stays fixed while the distribution changes. The new peak even exceeds the control maximum, which rules out a pure relabeling of the original lattice profile. A displacement combined with deformation remains possible.

## Derivation

As before, I = |Ψ₀|² is the transverse matter intensity. D = |χ_background|² − |χ_packet|² measures the local regulator depression relative to the point history at the same strength. The subscript 0 denotes a vector component. No charge or phase-current weight enters either marker. In local coordinates u = (z − y)/2 points inward. At both layers the source-free numerators vanish by reflection and the denominators are positive. Hence for either marker f,

    center(f) = Σ u f / Σ f
    center′(0) = Σ u f′(0) / Σ f(0).

D is a signed contrast. Its center is a diagnostic. The sums use the full support, including both shells at layer 3. The derivative is with respect to source strength, not time. The change of sign between successive matched readings gives a finite inward change of the matter center.

The native plane is preserved by the equations. At layer 2 write Ψ = (v,0,a) and χ = (z,0,h), using z here for the transverse regulator component. Let L be the raw weighted C19 difference, g = L(za − hv), P = |v|² + |a|², R = |z|² + |h|², T = P + R and K = P + 3(R − 361)⁵/19⁸. Stars denote complex conjugation. The previous values v₁ and h₁ are the layer-1 transverse matter and axial regulator. The transverse regulator at layer 1 vanishes. With step 1/19 the layer-3 rows are

    v₃ = 2v − v₁ + (−T v + 2 h* g / 361) / 361
    z₃ = 2z      + (−K z − 2 a* g / 361 − 2 Lz) / 361
    h₃ = 2h − h₁ + (−K h + 2 v* g / 361 − 2 Lh) / 361.

The first response generated z. Keeping it in the next area, density and spring terms is essential. These expressions and the layer-2 rows are substituted directly into the two markers. Each field is differentiated in independent local variables s G(i) at zero. The archived root enclosure supplies the initial intervals. There is no trajectory run or sampled source.

For a reflected pair with y < z in local coordinates, fold the derivative of the inward reading into coefficients of G(i) − G(mirror i). This already gives the derivative of the pair difference because the other reading has reflected coefficients. Sum once per pair with weight z − y to obtain twice the moment derivative. The previous harmonic certificate proves the outward sign for D and the opposite sign for I after negating its coefficients. The gain check uses the full positive G, adding off-pole zero rows and verifying the resulting integer identity independently. Its deleted-witness test must fail. The control calculation also evaluates the two markers by a separate substitution on symmetry classes.

## What this rules out

The Lean theorem `breaks` excludes any path that maximizes both markers at every reading from layer 2 through layer 3 or later. One neighboring site with a larger D than the matter maximum suffices. The conclusion allows arbitrary speeds and ties. It does not require the core to retain its shape. This rules out the shared-maximum definition for this mixed preparation. A regulator shell around matter could still accompany it without having its deepest point at the matter peak.

The periodic archived solution, the finite mixed launch and the two-site calibration are distinct. These are lattice-label diagnostics. They do not establish physical electron identity, sustained inward acceleration, a calibrated K or a deflection coefficient. The sign reversal invalidates extrapolation from the first outward response alone.

## Reproduction

Use the verified [Metric research archive](METRIC_TRANSFER.md) and its prescribed inverse. Run `python -B -S check_core_split.py <archive>` followed by `python -B -S check_core_gain.py <archive>` on the same unchanged inputs. The preceding full layer-2 moment signs come from `check_core_onset.py`. Run `python -X utf8 verify.py --old`, `python -X utf8 check_pins.py`.

Lean checks plane preservation, field reduction, finite support, conditional peak separation, center comparisons and gain implications. The archived root, finite gaps and coefficient arrays use external integer interval arithmetic. The 53 phases are separate launches. The result covers the two specified readings only.
