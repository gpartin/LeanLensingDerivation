# Which part of the light response reaches the next plane?

[PulseSlice.lean](LightDeflection/PulseSlice.lean) describes the pulse. The calculation uses the same populated two-site Maxwell launch, complex χ and Ψ, the v40.5 governing pair and the V3.7 action. It includes both ends of the [three-update record](PULSE_RECORD.md). No simulation or assumed ray trajectory enters the proof.

**The wave carries an inward contribution to both early detectors.** The direction depends on the difference of two normalized positions. Both can shift inward while the line between them slopes outward. The remaining comparison uses the actual changes in the forces during the third update. A second result cancels stored-power terms across adjacent planes for any recording length.

## Following a change through the 19-point stencil

D is the launch depth. The two detectors are at D + 5 and D + 6. The signed quantities below are first derivatives at zero source strength, taken in the orientation of the lab's lensing calculation. The strict signs use positive lateral launch offset and D + 6 < 0. Each site stores two complex vector fields. The detector reads a transverse χ component. The depth labels count stencil layers. Physical angles still require the internal clock and ruler.

1. A disturbance can move two depth labels in one update only along the long forward diagonal. When it reaches layer 3 at depth D + 3, a long step followed by a short step and the reverse order have equal control weight. At depth D + 5 only one previous neighbor can carry a difference between the two sides of the beam. All others are on the centerline or outside the reached region at that time.
2. Let O be the earlier signed moment evaluated on the full third-update screen, M the full [first interior transfer](PULSE_WAKE.md), and S the part of M driven by all the χ springs. Both O and M are negative. Counting the two path orders gives exactly S = (3/361) O. The existing phase and area bounds now give

       267/130321 ≤ M/O ≤ 1899/130321.

   This bounds the relative magnitude of two signed moments, approximately 0.205% to 1.457%. It is neither a transmission efficiency nor a gravitational coefficient.
3. At a receiving site of depth at least D + 5, the layer-four difference between the two sides is exactly 2/361 times the layer-three difference one long step back, minus the weak change of the coupled area force. The proof differentiates the actual χ–Ψ history. It includes clock phase and field strength.
4. Reversing the crossings and summing the lateral weights gives 1 and 9 for the two layers behind a cut, and 9 and 1 for the next two layers ahead. Contributions from the fifth layer appear with opposite signs in the two numerators. In the doubled numerator convention of PulseRecord, the parts isolated in `innerFeed` and `outerFeed` are

       near = (727/722) O + (343/361) M
       far  = (18/361) M.

   Both are strictly inward. These are partial contributions. The remaining force and power terms are included in the complete comparison below.

## The sign that still needs to be decided

Let R be the measured near forward reading divided by the far forward reading in the control. Both readings are strictly positive. The next update carries twice the earlier amplitude and adds a force increment. Expanding that recurrence in the signed power brings another 4 O into the near numerator. The remaining terms are grouped into W, the signed force contribution named `work` in PulseSlice. It includes the force paired with the earlier response at D + 3, the response to the force at D + 3 and D + 4, and the area correction at D + 5. None of these is dropped or assigned a favorable sign.

    T = (343 + (3615/2) O/M) / 18
    The three-update direction slopes inward exactly when
    W > (18/361) (−M) (T − R).

Lean proves T > 6910. Consequently an inward reading requires either R > 6910 or W > 0. This necessary condition alone does not decide the sign. The number 6910 is a bound on a crossover in this decomposition. No such value has been assumed for the actual ratio. The direction here is one early upstream secant. The physical test compares incoming and outgoing directions after passage.

## What cancels over an arbitrary recording

For any finite duration, let P(t) be the signed lateral moment of the control field paired with its mirror-odd weak response in the last two time layers at depth t. Define

    B(t) = P(t−2) + 10 P(t−1) + P(t).

After subtracting twice the interior contribution and the term mixing the two final times from twice the full numerator, what remains is exactly B(t) − B(t+1). Summing from plane t through plane t+k−1 leaves only B(t) − B(t+k). This holds even when the individual stored powers are nonzero. It is an identity for unnormalized numerators. The [measurement formula](LightDeflection/PulseSlice.lean) in `observed` keeps the mixed term and each plane's own forward normalization.

The new cancellation reduces the number of stored-power terms to control. It does not remove the mixed term, establish finite escaping energy or determine the asymptotic angle. Einstein's coefficient remains open.
