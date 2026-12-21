# How two receivers can agree on a direction

[Lean calculation](Checks/CommonDirection.lean) · [Measurement audit](RAY_OBSERVER.md) · [Single-mode ray](MAXWELL_RAY.md)

**The ray still turns outward relative to a reference that can be extracted from the same launch.** The result is conditional on single-mode geometric optics. For the actual pulse the alignment removes a measurement ambiguity and leaves the sign of the full energy turn open.

## What the observers record

Use the original two-site upstream preparation on the weak, populated point lens. In the plane of the encounter, stations record the transverse signal at neighboring sites and compare the rates of the χ clocks on either side. They keep the same local angular reference between the first mark and the reading of interest. They can have different angular zeroes and opposite handedness.

1. **Find the first mark.** In a finite sequence of receiving planes at the advancing depths, exactly one site per plane has a first transverse χ hit at the earliest possible update. For each finite range a sufficiently low positive threshold works for all the marks and all sufficiently weak sources. See `chiArrival`, `clockCount` and `locate`. The time count divides elapsed time by a quiet tick of that station. It uses a common recording start, without equating seconds with lattice updates.
2. **Find the direction.** Look one update back in the local 19-point stencil. Exactly one neighbor has a transverse χ or Ψ disturbance. The arrow from that neighbor to the first hit defines forward. Following those links backward from the far receiver reaches the near receiver's mark. The algebra labels this input 14. Observers identify it from the activity. It has no transverse increment and has a positive longitudinal increment in the two local ruler units. See `onlyPort`, `traceBack`, `components` and `markDirection`.
3. **Identify inward.** Just before arrival, compare the two transverse neighbors' χ clock rates. They are still undisturbed by the pulse. For positive impact and sufficiently weak positive source strength the clock facing the source is slower. The proof uses the actual point-source Green function and the pre-arrival clock law. See `sourceSide`. At zero source the rates tie. We use a right-hand weak-source limit.
4. **Compare angles locally.** Subtract each instrument's reading of its own mark from its reading of the signal. Order the two sides with the clock comparison. Independent angular offsets and label reversals cancel. This compares with a measured line of propagation. It is not a proof of unique parallel transport on arbitrary paths. See `cancel`, `calibrated` and `readRate`.

## Does the sign change?

Inward is positive. Use the same source-off reciprocal units on both diagonals. For a positive miss distance b and half-length L, the limit of the calibrated normalized ray reading divided by source strength equals

    C_ray × L / √(b² + L²) < 0.

The theorem `outward` also gives a negative reading for sufficiently small positive source strength. Theorem `distantSign` recovers the negative ray coefficient for every solution of the previous ray equation, taking the weak derivative first. The mark supplies a direction only. The ray angle still comes from the geometric-optics model.

For this experiment `registered` selects the links crossing the actual inner planes, including cuts between the mark depths. For a measurable flight with the launch upstream it gives exactly the original four-plane turn after local alignment. Nothing in this proof identifies the leading mark or the single-mode ray with the energy of the entire escaping pulse.

## Sensitivity and assumptions

The mark fades. The bound on the sum of the two transverse amplitudes is (1/20)ⁿ times the launch amplitude at step n. Theorem `threshold` specializes the existing late-detection result. No fixed positive fraction of launch amplitude can resolve the mark arbitrarily far away. The clock difference can also become arbitrarily small. The distant result is an ideal measurement limit. It is not a guarantee for a noisy instrument.

The construction assumes access to local stencil records, the prepared receiving planes, resolved arrival layers, adjacent clock-rate comparisons and stable local axes over each comparison. A generic observer with only one uncalibrated clock has no such guarantee. No external direction, new launch, simulation or mass calibration was introduced.

## Reuse

Local LeanLensingDerivation working tree based on 284352eb7b57443b422104886e9e9c8839aa8028. Reuses the ray and observer checks, RadarMatch, the packet cone, the leading-site and threshold bounds, the pre-arrival clock law and the exact Green ordering. Existing pins retained for Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, Metric baecb6ed73140d018e817291b609d29e85c48594, Maxwell 8ba1c40fa36fa88d01a8c658680f2f33d920c64f and C19Core 256162ba4119650411258c4776638458ad21a481. Discovery used 24 local checkouts and cached public leads.
