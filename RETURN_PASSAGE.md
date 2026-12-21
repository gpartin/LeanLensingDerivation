# What remains after all returns?

20 December 2026 · Paper 45 v40.5 · V3.7 · [Lean module](LightDeflection/ReturnPassage.lean) · [Finite measurement](CHANNEL_PASSAGE.md)

**The finite-window result does not determine a final escaped fraction or an inward angle.** There are two specific obstacles, and an exact test for one fixed launch.

## Why extending the finite proof fails

The finite proof places a matched set of tones on a patch containing the backward cones of the receiver readings. With every extra update the cone reaches farther. [coneEnd and fixedLaunch](LightDeflection/ReturnPassage.lean#L315) show that for fixed launch support, sampling scale and even one receiver, the coverage hypothesis eventually fails. The underlying evolution can still be followed. Repeating the coverage argument with a bigger patch changes the initial conditions.

The finite set of m equally spaced frequencies creates another issue. [repeatShape and rephase](LightDeflection/ReturnPassage.lean#L19) prove that their scaled envelope repeats after 2πm. At each multiple of this time the Maxwell-filtered current in the limiting profile returns to exactly its positive peak. [late](LightDeflection/ReturnPassage.lean#L86) connects an arbitrarily chosen repeat to actual finite observations in the nested weak regime when the mask covers that reading. This effect already occurs in the control. It does not prove indefinite recurrence of any one fixed compact launch or a reflection from gravity.

[continuousBand and envelopeTail](LightDeflection/ReturnPassage.lean#L107) give a useful distinction. At each fixed scaled time, letting m grow first gives the peak current times sinc²(t/2), where t is time relative to the peak. For t > 0 this is at most 4/t² times the peak current. The continuous-band envelope clears. This estimate concerns the limiting envelope and gives no uniform late-time bound for a fixed nonlinear source.

## One launch from time zero

Hold the launch mask, source location, sampling, pulse amplitude and source strength fixed. For each lane we sum signed currents from the first update, including every later return. The launch mask is never enlarged. The same definitions apply to the raw transverse signal, the two-sample Maxwell receiver and its residual.

[tapCost and currentSum](LightDeflection/ReturnPassage.lean#L139) give a sufficient condition for convergence. On each observed link, sum the unfiltered χ link energy in time. If these sums are finite, the existing C19 window and flux inequalities control the absolute signed currents and the moments in the finite detector. The stronger condition of absolute convergence is sufficient here. Direct signed cancellation could also give convergence.

[ledger](LightDeflection/ReturnPassage.lean#L220) separates the exact complete reading into the signal before the scheduled window, the signed reading from that window and the signed returns after it. The early and late corrections to a window-only estimate are bounded using [gateError](LightDeflection/ReturnPassage.lean#L278). Take the absolute value of the net early reading and add the sum of the absolute later increments.

Let I denote the incoming raw reading during its window, η the verified relative tolerance, and A and E the incoming raw and outgoing filtered correction allowances. Let R be the all-time ratio of outgoing filtered current to incoming raw current. [escapeError](LightDeflection/ReturnPassage.lean#L292) proves, under the exposure and finite comparison hypotheses, that when A < I the ratio exists and

    |R − 1| < (η I + E + A) / (I − A).

A large unknown A or E prevents assigning a percentage. Even with the allowances, R describes the chosen receiver links. Identifying a fraction of all original Maxwell energy additionally requires accounting for other links, modes, and energy initially downstream.

## The four receivers

[afterReturns](LightDeflection/ReturnPassage.lean#L261) applies the same four-receiver geometry to the complete time sums. With finite exposure and positive final filtered currents at each receiver in both runs, the control-corrected turn approaches the incoming angular change minus the outgoing angular change. Both use the final lateral moments divided by their individual final currents. The source-on and source-off records share the same launch.

[inward](LightDeflection/ReturnPassage.lean#L342) gives the sign test in the positive-impact convention. The incoming angular change must exceed the outgoing one for a strictly inward turn that stays above a positive margin after sufficiently many updates. The proof establishes the test, without establishing the inequality for the actual fields. No source derivative was passed through an infinite sum.

## Scope and reuse

The next mathematical requirement is control of late unfiltered link energy, or the signed current tail directly, for the fixed coupled packet and control. The remaining angular test requires the signed lateral moment as well as the energy. No simulations, fitted coefficients or new dependency pins were used.

The owner working tree at 284352eb7b57443b422104886e9e9c8839aa8028 supplied ChannelPassage.localFlow, weak and source, the original gate and geometry, Modes.windowLink and fluxBound, PulseFlyby.tailBound, PulseSpeed.localized and the native C19 reach results. Discovery covered 24 local checkouts and 21 public repositories. The Gauge continuum result, Lorentz axial identity, separate three-sector witnesses, Newton calibration and DarkMatter spatial decay do not supply local time decay for this shot.
