# Adversarial review

## Stage 14i review

[The bounds](SURVIVING_BOUNDS.md) apply to the signed, cumulative component-0 work at six sites.

| Challenge | Finding |
| --- | --- |
| Critical. Can the small-source limit be exchanged with the long-time limit? | No such step is used. `finiteQuadratic` has a cutoff-dependent coefficient. `weakPassage` explicitly requires constants independent of the cutoff. |
| Critical. Do squared differences control the entire effect to quadratic order? | No. The one-factor response has a bound proportional to the square root of their sum times the reference scale. It can compete with the early signal at first order. |
| High. Does exceeding the minimum prove a reversal? | No. The norm bound discards signs. Equality also leaves the strict sign open. |
| High. Did we drop a boundary or a storage term? | `netBound` retains both endpoint corrections and uses the full current. `reducedInterval` removes the corrections only under clearance. |
| High. Does persistence describe every individual update? | It describes cumulative lateral readings after the first window. A negative limiting direction also requires a positive finite forward total. |
| Control | Reflection gives exactly zero lateral reference signal at every cutoff. The reference still contains the launch and the populated ambient field. The optimized inequality includes zero reference power. |

## Stage 14h review

[Accumulation](ACCUMULATION.md) separates exact identities from long-time hypotheses.

| Challenge | Finding |
| --- | --- |
| Critical. Does removing the endpoint prove attraction? | No. The signs of the cross terms, complex steps, area coupling and boundary work remain undetermined. `netVerdict` requires the actual limit to exceed the threshold. |
| Critical. Could grouping hide alternate cutoffs? | Yes without control. `afterSmall` uses local clearance to prove vanishing increments before `pairedPassage` infers a full limit from the paired sums. |
| High. Can bounded localization replace a decay proof? | No. `noUniversalLimit` verifies a localized period-three solution with zero measured currents but a nonconvergent change sum. It has χ = 0 everywhere and lies outside the incident preparation. |
| High. Does the first area term establish direction? | Both preparations give the same first contribution. Reversal removes it from their difference only. |
| High. Could the screen miss outgoing energy? | Yes. `allSitesTest` independently covers all reachable sites at each finite horizon, including returning work. It does not establish the outgoing far-field angle. |
| Sign control | `changeBaseline` gives zero field-change moment for a centered launch or zero source at every horizon in the original orientation. |

## Stage 14g review

The [departure calculation](DEPARTURE.md) proves exact cancellations. Claims about the final direction still require additional estimates.

| Challenge | Finding |
| --- | --- |
| Critical. Does extra kinetic energy on the inward side prove bending? | No. Even bonds with zero sideways projection deposit more on that side. `storedGap` separates arrival position from transfer direction. |
| Critical. Does the positive threshold predict outward deflection? | No. It is specific to the split in `clearingLaw`. At zero late updates the endpoint restores the negative early reading exactly. The threshold is measured in units of the signed moment. |
| High. Was decay assumed? | `clearedBalance` is conditional on local fading and bounded forces. Neither is proved for the actual histories. The exact finite-time identities need neither. |
| High. Could the changing background do work even if the clock radius stays fixed? | Yes. `driftChanges` retains changes in the other vector components and both loads. A phase change can affect the area term. |
| High. Could radiation escape the detector? | `noOmission` covers component 0 within an expanding region at finite time. It does not establish coverage by the fixed screen or separate outgoing and returning radiation. |
| What if both orientations share the same early storage? | `twoRelease` proves they do. `reversalLimit` cancels the common threshold under local clearance and convergence. |

## Stage 14f review

[Following the remaining energy](PASSAGE.md) gives a finite balance and a conditional full-window result. The interpretation as established gravitational lensing still fails review.

| Challenge | Finding |
| --- | --- |
| Critical. Does the simplest finite preparation retain the direction of the input? | A patch sampled on only the cut plane gives identical histories for opposite carriers. `onePlane` holds for every time. Use `tandem` to preserve the sign of the direct initial pair. |
| Critical. Can the measured early imbalance identify incident direction after that repair? | No. `matched` proves equality of the early records and the additional sideways term. Reversal is an independent control alongside `staticControl`. A shared inward response can still be physically relevant. |
| High. Is the extra inward term a new arrival? | The centered current includes the same two-layer product on consecutive steps. `throughWindow` retains the final endpoint. The coupled term and the next time pair have no proved net sign. |
| High. Does the infinite sum exist? | `balanceIff` requires vanishing endpoints and chronological convergence. `survivalIff` requires summable square costs. No sign is inferred from a formal infinite sum without convergence. |
| High. Could work leave the screen? | Yes. The first-window coverage proof cannot be extended by assumption. These measurements concern one component on a fixed aperture. |

## Stage 14e review

The [local inward sign](WAKE.md) holds within the stated launch, time and detector restrictions. Three stronger interpretations fail.

| Challenge | Finding |
| --- | --- |
| Critical. Is this specific to a propagating light wave? | No. `staticControl` proves both early readings are unchanged with the phase step set to zero. A sharp patch released from rest can give the same signal. |
| High. Is the first light generally undeflected? | The straight signal is forced by the unique fastest diagonal path and the specified measurement. Different launch geometries or detector thresholds require separate proofs. No priority claim. |
| High. Does the whole pulse bend? | Open. `lateCriterion` identifies the exact signed derivative required to cancel the initial advantage at a symmetric aperture. The tail hypotheses and positivity of the total forward reading remain unproved. |
| Could the detector omit an opposite contribution? | `restOfPlane` excludes all other sites on this plane for two updates. `behindTip` includes all seven advancing links at the sending site. Other planes and later times are outside this check. |
| Could interference or a continuum approximation flip the sign? | `greenOrder` proves the strict lattice inequality. `exitExact` includes both paths, and the derivative uses complex overlaps. The independent rational check tests weights, paths and both signs. |
| Can the result be applied to a wide leading sheet or strong source? | No. The isolated tip, gap, b ≥ 2 and sufficiently small positive strength are used. The measured component and allocation of work are fixed. |

## Stage 14 review

The [finite-pulse calculation](PULSE.md) establishes the early reading and a conditional sign criterion. The claim that it establishes inward or outward lensing for the full off-center pulse fails review.

| Challenge | Finding |
| --- | --- |
| Is the incident signal localized? | `compact` proves finite support of the difference at each finite time. The carrier is restricted on two layers. The cutoff can excite other modes. `infiniteCarrier` confirms that summing the original plane wave forever would diverge. |
| Can the interface contaminate the result? | `dark` and `transverseOnly` show zero transverse work without illumination. The illuminated interface can still exchange energy with the pulse. |
| Is the current tied to the field equations? | `decompose`, `ledger` and `volumeBudget` derive the chosen antisymmetric current, prove internal cancellation and keep the remainder explicit. Discarding it would assert an unverified conservation law. |
| Is a zero sideways result caused by darkness? | `firstWindow` proves a strictly positive forward reading at the same site. `fixedWindow` separately identifies observations that end too soon. |
| Is the baseline biased? | `parity` preserves forward and reverses lateral readings under source-centered reflection. `noBias` removes the zero-source offset for symmetric preparations and apertures. `central` sums the centered lateral signal exactly. |
| High. Does a late signal reverse the measured sign? | Open. `signTest` requires summable bounds at fixed sites and a sufficient finite margin. A bound along a moving front cannot establish temporal decay at a fixed detector. |
| High. Is this the physical beam angle? | Open. The quantity measured is a specified component of directional work. Control aperture losses, other components, the second transverse direction and background exchange before interpreting it as a physical deflection. |

## Evolving transition review

The [transition result](DYNAMIC.md) passes for a sharp plane preparation and its earliest diagonal arrivals. Two high-severity gaps remain for a physical lensing claim.

| Test | Finding |
| --- | --- |
| Is the profile continually imposed? | No. `native` and `forced` verify both directions of the unrestricted variation. `cross` uses only layers 0 and 1. The gravity reference is used for comparison. |
| Is the first signal assumed? | No. `bounds` checks all 18 offsets. `cone` and `incoming` reduce to a single contributing bond only on the farthest new diagonal. `transmission` proves a nonzero signal with an exponentially decreasing upper bound. |
| Does conversion require gravity? | No. Conversion occurs even at zero source strength because the ambient state is populated. `responseLaw` isolates the derivative, including changes of both radius and population. Its off-source condition concerns the preceding site. |
| Could phase or normalization change the split? | `eigenspaces` checks the complex phases, both eigenvalues and orthogonality. `twoReadings` uses the field norm at zero strength. The earlier planar calculation uses transmitted power in bond variables. The two numbers answer different questions. |
| High. Is this a localized beam? | The original plane join can itself radiate. Stage 14 adds a finite patch and matched subtraction. Later interface effects remain open. |
| High. Do these fractions decide direction? | Open. They describe one transverse pair at two first arrivals. Neither the 1/r intensity response nor a local fraction supplies the outgoing transverse current integrated over a pulse. No angle is inferred from either. |

## Maxwell entry review

The [two-mode result](LENSING.md) passes for a flat, lossless normal join and separate energy measurements. It does not resolve the high-severity physical limitations below.

| Challenge | Result |
| --- | --- |
| Can the exact vacuum and point-source histories be spliced into one common-load equilibrium? | Blocked. `distinctLaunch` separates the states and `noFlatVacuum` checks the incompatible vacuum load. The time-dependent construction above avoids the common-load hypothesis. |
| Is there any native conversion? | `passage` checks the linearized response. `Dynamic.second` derives the nonzero transverse Ψ component on an actual free history. This does not determine a transmitted percentage. |
| Could the sign be an artifact of imposing a launch weight? | `project` decomposes the unit χ trace in bond coordinates. `matchingLimit` and `solve` fix the amplitudes under explicit trace, slope and regularity assumptions. There is no fitted weight. A varying or discontinuously loaded layer could give different amplitudes. |
| Does the current conserve power? | `conservation` and `pulseBudget` close the budget. `check_lensing.py` independently solves the two-component matrix problem and checks the sign with a different derivative calculation. |
| Does a detector necessarily report the inward result? | No. A window closing before the second arrival misses the inward mode. An instrument sensitive only to χ or to a coherent superposition requires its own calculation. `fullFlash` is a mean of energy-resolved angular readings. |
| Can the mixture reproduce the standard −4 benchmark? | `endpoints` excludes that value for all nonnegative two-mode averages with this clock calibration. No claim about physics outside those assumptions follows. |

## Outer-mode review

**Decision.** The scoped first-order optical result passes review. The claim that a physical light packet has been shown to bend toward a mass fails. The optical prediction on this branch points outward, and the full packet calculation remains open.

## Findings that limit the physical claim

| Severity | Challenge | Disposition |
| --- | --- | --- |
| Critical | Does this give the observed attractive point lens? | No. With positive b pointing away, the distant derivative is positive. The matched attractive comparator is negative. The theorem `benchmark` checks the signs for all positive μ and b. Changing angular convention changes both signs together. |
| High | Does the emitted Maxwell wave select the outer root? | Open. The Maxwell carrier has vanishing Ψ and fixed χ norm 19. The gravity family has nonzero Ψ and ambient radius 15.130466. The optical eigenvector has both components. `vacuumFlux` and `occupiedMode` are separate checks. |
| High | Does native packet energy follow the phase? | Open. `work`, `modeFlux` and `fluxAngle` concern the principal quadratic model and one mode. The full update may transfer energy to other modes. The transverse and forward residual bounds in `detectorLimit` are hypotheses. |
| High | Can the weak, optical and packet limits be interchanged? | No such interchange is used. `opticalLimit` differentiates the index at fixed mesh and then refines. The phase is constructed from that continuum derivative. Neither a spatial derivative of a pointwise limit nor a uniform finite-strength packet bound follows from it. |

No high or critical logical defect was found in the scoped theorem. The findings above prevent promoting it into a full light-deflection result.

## Attempts to break the calculation

1. **Wrong source or clock.** `sameHistory` uses the free point history, the same measured χ clock and the exact lattice Green equation away from the origin. The theorem `occupiedExterior` checks the Metric result at the corresponding local amplitudes. A homogeneous symbol evaluated locally differs from an evolving inhomogeneous packet.
2. **Freeze the matter field.** `frozenControl` checks the sign change in the response numerator. The derivative of the required population supplies the negative contribution −15(X−1)⁴F. Dropping it produces a spurious attraction. The fixed load follows the chosen family and does not assert uniqueness of that family.
3. **Forget spatial regulation.** The squared spatial factor is x/f and the squared time factor is x. Their ratio is 1/f. Ambient normalization gives F/f. The variable x remains inside f. No lattice index is declared to be a physical distance.
4. **Choose a curved path by hand.** `gradient` obtains the transverse derivative from a logarithmic phase and recovers the imported heading. `uniqueCorrection` fixes the integration constant at the incoming plane. `firstOrder` tests the value and strength derivative of the squared-gradient residual. This leaves higher orders unconstrained.
5. **Check signs and factors of two.** `reflected`, `noSource`, `noFlight`, `outwardAngle` and `distant` test reflection, null controls, finite length and large distance. The angle comes from arctan of the gradient ratio. Reflection is a check of the signed formula on the other side. The logarithmic construction is proved for b > 0.
6. **Change the detector weights.** `meanPositive` requires a lit, nonnegative, one-sided aperture. A symmetric two-sided aperture can cancel the signed effect. `reversalCost` bounds the transverse residual required for a nonpositive reading relative to that finite reference bundle. This does not rule out such a residual.
7. **Check rounding independently.** `rootBracket` and `coefficient` use rational bounds. The separate decimal diagnostic in `check_sign.py` evaluates the symmetric stiffness matrix directly. The coefficient is about +0.0297516165 with the required population response and −0.36908398 with population artificially fixed. The diagnostic is a check on the algebra and uses no simulated histories.
8. **Audit proof integrity.** Run `python verify.py`. It builds all 104 proof modules and examines the compiled declarations, permitting only propext, Classical.choice and Quot.sound. Imported projects can emit pre-existing linter and module warnings.

## Next proof target

For the two-plane reference, bound the local sum of squared force factors and centered displacements over all time. Control their differences under a weak source, or use signed cancellation directly. Verify forward transmission independently.
