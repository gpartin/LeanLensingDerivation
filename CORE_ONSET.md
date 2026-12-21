# Does the core turn at the first response?

[Mixed launch](MIXED_ONSET.md) · [Lean](LightDeflection/CoreOnset.lean) · [Interval checks](check_core_onset.py)

**The peak stays on the same line. The profile changes shape and leans outward.** At the first source-sensitive update both flanks of the matter peak lose intensity compared with the matched control. The side toward the source loses more. A rigid sideways translation of an unchanged, single-peaked profile cannot explain that pattern. A deformation plus motion remains possible.

## What counts as the core?

Use the two markers from the archived Metric wave, adapted to a populated exterior. The core candidate is the common peak of transverse matter intensity and the depression in regulator density. The fields at each site are complex vectors. No signed charge or phase current enters the markers.

    I(s,i) = |Ψ₀(s,i)|²
    D(s,i) = |χ_background(s,i)|² − |χ_packet(s,i)|²

The subscript 0 selects the transverse matter component. The regulator norm includes all three components. The source parameter is s. Subtract the point history at the same site and source strength to remove the regulator gradient present even without the packet. Compare these two markers against their separate s = 0 controls. Positive u = (z − y)/2 in local patch coordinates points inward. These are lattice labels. No conversion to an internal ruler is assumed.

At both input layers the packet's transverse field inside the patch is fixed as s changes. Its regulator there also stays fixed, while the exterior reference used in D already varies. Consequently D alone cannot diagnose transport. At layer 2 the native update changes both packet fields. We use the full 9 × 3 × 3 block and the complete newly activated shell. Outside it both markers vanish by finite propagation.

## Direction

For each of the 53 independent starting offsets from −26 to 26 and each integer B ≥ 7, compare the mixed preparation centered at (0,B,−B) with its control. For sufficiently small positive s at fixed B and offset, the strict maximum of I and D occurs at the same site as in the control. Both maxima lie at local (0,0,0) except for offsets 25 and 26 where both are at (−1,0,0). The longitudinal change is also present without the source. Neither case shows a transverse hop. A strict discrete peak can remain fixed during a small continuous displacement.

On the plane through the common maximum compare the three inward sites with their reflections across y = z. The linear response of the near-minus-far difference is negative for I and D on all 159 pairs. Both corresponding normalized first moments, Σ u f / Σ f, shift outward when summed over the full support. Each control numerator vanishes by reflection and each denominator is positive. D is a signed contrast, so its moment is a diagnostic. The signs also hold for the local contrasts without any distant tail.

Two checks guard against overinterpretation.

* Four of the 1,431 matter comparisons inside the original block lean inward, all off the peak plane. The near sites have (y,z) = (−1,0) or (0,1) with x = 2 at offset −5 or x = −2 at offset 1. The full moment includes them.
* Raw regulator density is lower on the inward flank. Its local background falls even more. Subtracting the background reverses the apparent direction of the depression. Treating an absolute low value of χ as the location of matter would conflate two effects.

## Where the asymmetry comes from

Inside the original patch let v be the transverse matter at layer 1 and z the value at layer 2 in the control. Write p for axial background matter density. The initial area field is unchanged, including across the boundary. The native transverse update gives exactly

    Ψ₀(s) = z − [p(s) − p(0)] v / 361
    I′(0) = −2 Re(conj(z) v) p′(0) / 361.

The real overlap is positive on both sides of the peak plane for the three reflected pairs. The population slope is positive and larger inward. Thus both sides dim. A shift of up to one sample spacing toward either side of a profile monotone on both sides of its maximum would brighten or preserve at least one of the two samples on the inward-outward diagonal. This excludes pure translation of that fixed profile. It does not exclude a smaller shift accompanied by deformation or a change in overall intensity.

The regulator calculation includes the new transverse component, the on-site well, the area term, the full regulator spring and the derivative of the exterior. The checker evaluates the layer-2 expressions from the initial pair. It uses the archived root intervals and the mirror and harmonic bounds from the mixed-onset calculation. No sampled source field, time-stepping run or fit is used.

## Evidence boundary

Lean proves the matter row and slope, finite support, peak persistence given a strict gap, the harmonic sign implication, the moment comparison and the rigid-shift obstruction given positive overlaps. External integer interval arithmetic checks the actual gaps, overlaps and signed derivatives, including the regulator calculation. The finite arrays and archived root are outside the Lean kernel. Run `python -B -S check_core_onset.py <Metric-research-checkout>` using the [original archive and inverse](METRIC_TRANSFER.md), then `python -X utf8 verify.py --old`, `python -X utf8 check_pins.py`.

The audit covered 580 Lean modules including 12 new theorems. The checker rejected a spoiled peak, a reversed matter response, an omitted shell site and a false flank overlap at offset zero.

These launches are independent start phases, not successive ticks. Only the archived periodic wave has a sustained translation certificate. This calculation does not identify a physical electron or replace the two-site probe. Sustained motion of the deformed core, a physical acceleration and the deflection coefficient remain open.
