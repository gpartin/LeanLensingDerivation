# What determines the sign of the six mirrored pairs?

[Lean proof](LightDeflection/PulseRatio.lean) · [Six-pair formula](PULSE_INTERACTIONS.md)

Lean proves the six-pair sum is zero for a centered launch. For a launch to one side, the calculation gives a strictly negative part and a bound on the other contributions. **The sign of the full off-axis sum is open.**

The calculation keeps the populated two-site Maxwell launch, the v40.5 complex χ and Ψ equations, the V3.7 action and the 1/19 update. It compares the first three updates after two prepared layers on the two planes D + 5 and D + 6, with D + 6 < 0. These are lattice depth labels. The weak-source derivative is at zero source strength with the launch fixed. No simulated trajectory or measured parameter enters the proof.

## The forward readings

Let L and H denote the positive forward readings at the near and far planes in the zero-source control. R = L/H. Let Pₖ and Xₖ be the unweighted sums of squared transverse χ amplitudes at depth D + k on time layers 3 and 4. The proof counts crossing bonds in reverse, using [the stencil](LightDeflection/DepthFlux.lean), [the previous reading](LightDeflection/PulseFront.lean) and [the complete energy record](LightDeflection/PulseRecord.lean).

    4 L ≥ P₃ + 9 P₄ + X₃ + 9 X₄ + 156 X₅
    4 H ≤ P₄ + X₄ + 9 X₅ + (8/361) P₄
    4 (L − 9 H) ≥ P₃ − (72/361) P₄ + X₃ + 75 X₅

The unique leading site gives P₄ > 0. Two orders of the same path to one neighboring site combine before squaring. That site alone gives P₃ ≥ 16 P₄. Hence **R > 9**. The middle pair of strips has multiplier 9 − R < 0. Its contribution still depends on the sign of the paired field derivative. The earlier conditional estimate for R ≤ 7 does not apply here.

## Cancellation in the derivative

N and F are the two complete lateral derivative numerators from [PulseOverlap.records](LightDeflection/PulseOverlap.lean). In Lean F is PulseRecord.upperGap. Let S be PulseInteractions.test. Positive S means a negative angular slope, the inward direction for positive lateral offset.

    S = N − R F = (N − 9 F) − (R − 9) F
      = B + E − (R − 9) F

Here B is PulseOverlap.balance at 9. E is the D + 3 bond interaction plus the D + 5 projection against 90 X − (5/4) z. In this projection X denotes the complex final field at a site and z the prior field one long diagonal behind it. The D + 4 band cancels exactly from N − 9 F. It remains in F. The calculation never replaces R with 9.

For positive lateral offset, O = PulseSlice.old is strictly negative. The bound on the transverse product in [PulseInteractions](LightDeflection/PulseInteractions.lean) limits the departure from the axial spring to (62/361)(3/361) times the magnitude of z. Keeping the axial factor separate gives a tighter bound on how much of the phase response is received. Together with [the local force bounds](LightDeflection/PulseRegulation.lean), Lean proves

    B < 0.009 O < 0
    |90 X − (5/4) z| ≤ 0.506 |z|
    |E| ≤ errorBound

The last bound sums the D + 3 and D + 5 costs with absolute lateral weights. The constants are rational bounds, not estimates of the angle.

## What would decide the sign?

The theorem signRule gives three exact alternatives. Define T = (B + E)/(R − 9). The denominator is strictly positive.

| Far numerator | Six-pair sum | Early angular slope for positive offset |
| --- | --- | --- |
| F < T | Positive | Inward |
| F = T | Zero | Zero |
| F > T | Negative | Outward |

Inward bending requires E − (R − 9) F > 0.009 (−O). An upper bound on the size of E alone cannot establish this. The missing comparison is between the signed bond response in E and the far numerator F on the same source history. The centered case follows independently from reflection of the full field at every source strength, then differentiation.

This result concerns one early upstream record. It establishes neither sustained bending nor a value for the deflection coefficient. The whole-passage light response and the independent matter calibration remain separate requirements.
