# Light deflection from C19

## Research question

Send a narrow light signal past a positive point source. In the ambient frame, let z run from −L to L and launch parallel to the z axis at transverse coordinate b > 0. Increasing b points **away** from the source. Determine the sign and size of the outgoing angular change per unit source strength. No geodesic equation, fitted lensing coefficient or prescribed photon force is an input.

## Implementation status

| Stage | Result | Main checks |
| --- | --- | --- |
| 1 | Complete for a weak point source | `sameHistory`, `opticalLimit` |
| 2 | Complete on the prepared outer branch | `occupiedExterior`, `response`, `coefficient` |
| 3 | Complete through first order | `uniqueCorrection`, `phaseGradient`, `firstOrder` |
| 4 | Complete for the phase direction. Outward | `pointDeflection`, `reflected`, `benchmark` |
| 5 | Local energy direction complete. Detector selection open | `vacuumFlux`, `fluxSlope`, `fluxAngle` |
| 6 | Conditional transfer and reversal bound proved. Native packet propagation open | `meanPositive`, `detectorLimit`, `reversalCost` |

## Maxwell entry and gravitational lensing

[Full two-mode calculation](LENSING.md). The original stages above describe the outer-mode calculation. The additions below test whether that selection describes a measured signal.

| Extension | Result | Lean checks |
| --- | --- | --- |
| 7. Native arrival | Two steps of the linearized update, under explicit incoming support conditions | `passage`, `noPure` |
| 8. Inner mode | Same weak source and an inward first-order phase angle | `innerIsMetric`, `SlowPhase.pointLimit`, `SlowPhase.firstOrder`, `innerTurn` |
| 9. Entry conditions | Complete for lossless normal incidence in the frozen principal model | `project`, `matchingLimit`, `transmittedModes`, `conservation` |
| 10. Flash and detector | Earlier outward arrival, inward angular mean for both pulses in the specified model | `travels`, `joins`, `exitFlux`, `fullFlash`, `early` |
| 11. Freely evolving transition | Complete for a sharp two-layer join. Exact nonlinear front for the specified polarized launch | `native`, `forced`, `joined`, `transmission` |
| 12. Local readout | Complete at the first two leading sites in the zero-strength reference | `eigenspaces`, `twoReadings`, `fractions` |
| 13. Weak source response | Complete for the second-arrival transverse Ψ squared amplitude | `signalLaw`, `responseLaw`, `distantResponse`, `weaker` |
| 14a. Finite launch and control | Complete for a two-layer finite patch. Only finitely many sites differ from the control at any finite time | `compact`, `dark`, `spot` |
| 14b. Native work | Complete for the specified bond allocation. Local work and potential changes retained | `ledger`, `reverseCurrent`, `internalCancel`, `volumeBudget` |
| 14c. Directional tests | Complete for the incoming carrier, symmetric controls and the first illuminated arrival | `planeDirection`, `infiniteCarrier`, `parity`, `central`, `nullEarlyRate` |
| 14d. Weak response | Finite times complete. Infinite window requires summable bounds and a lit detector | `packetSmooth`, `finiteResponse`, `completeResponse`, `remainingBound`, `signTest` |
| 14e. [First plane behind the tip](WAKE.md) | Complete for two updates, isolated leading site, b ≥ 2, weak positive source, component 0. All three pairs favor the source | `greenOrder`, `exitExact`, `restOfPlane`, `allPairs`, `inward`, `behindTip` |
| 14e. Control and later arrivals | Phase-independent early readings proved. Full-window sign reduced to a conditional inequality | `staticControl`, `marginPos`, `lateCriterion` |
| 14f. [Remaining transfer](PASSAGE.md) | Exact for every finite time. One direct χ term of the next reading is inward for the Stage 14e preparation | `splitLink`, `throughWindow`, `echoSign`, `largerMargin` |
| 14f. Direction controls | One plane erases incident direction. Two planes preserve it, but both orientations share the early readings and lateral carry | `onePlane`, `oppositeInputs`, `orientationTest`, `matched` |
| 14f. Full-time tests | Proved conditional tests at fixed strength, including chronological cancellation, explicit square bounds and comparison of orientations | `balanceIff`, `energyEstimate`, `survivalIff`, `fullContrast` |
| 14g. [Temporary storage](DEPARTURE.md) | Exact local and volume identities. The first kinetic moment is more negative than four times the early lateral reading in the Stage 14e normalization | `storedGap`, `polarWindow`, `initialBalance`, `twoRelease` |
| 14g. Spatial coverage | Every finite horizon covered for component 0. Direct χ spring cancels from interior drift | `driftChanges`, `noOmission`, `fieldBalance` |
| 14g. Departure | Exact finite-time identity and conditional cancellation for a cleared screen, with matched reversal | `clearingLaw`, `clearedBalance`, `reversalLimit`, `persistence` |
| 14h. [Changing χ and Ψ](ACCUMULATION.md) | Exact first change, reflection controls, two-step residuals and quartic endpoint cancellation | `firstAreaOnly`, `differenceSum`, `changeBaseline`, `telescoping` |
| 14h. Accumulation | Full spatial sign test at finite times. Conditional long-time criterion for the screen. Period-three counterexample to unconditional convergence of the change term | `allSitesTest`, `netVerdict`, `pairedDirection`, `noUniversalLimit` |
| 14i. [Interaction bounds](SURVIVING_BOUNDS.md) | Interior bound, signed reference comparison, quadratic error at each fixed cutoff, and minimum squared change for reversal | `intervalBound`, `netBound`, `cannotReverseAlone`, `reversalRequires` |
| 14i. All-time criterion | Uniform bounds on detector inputs suffice for convergence. A strict margin gives sustained inward lateral readings. A positive forward total supplies a direction | `everyCutoff`, `weakPassage`, `sustainedRatio` |
| Full off-center pulse | Open. Prove the uniform bounds and coefficient gap or bound the signed response more tightly. Verify forward total, outgoing component separation and aperture coverage | [Remaining estimates](SURVIVING_BOUNDS.md#what-remains-open) |

## Proof plan and acceptance tests

1. **Source.** Use Gravity's rotating, populated point history, including its energy derivative and its clock readout. Remove the stencil correction only off the source. Differentiate in strength at fixed mesh before taking the long-distance limit.
2. **Optical response.** Resolve the same radius and population in Metric's outer characteristic. Use the actual radius-dependent population at fixed rotation load. Derive the change of the squared index from the clock and spatial metric together. Check sign and numerical bounds independently.
3. **Wavefront.** Construct the incoming plane phase and its first correction. Differentiate it in both coordinates and show that the static optical dispersion residual and its strength derivative vanish at zero strength. Fix incoming transverse phase to zero and test uniqueness.
4. **Angle.** Compute the outgoing angle from the phase gradient. Check the sign, zero flight length, distant endpoints and inverse impact dependence. Compare with the attractive weak-field benchmark using the same fractional clock dent.
5. **Energy.** Check the vacuum Maxwell flux and the local occupied characteristic separately. Derive any alignment from the quadratic energy and the mode equations. A detector must have nonzero signal for its direction to count.
6. **Packet transport.** Launch a finite-energy transverse packet on the very same occupied history. Bound full update error, mode conversion and concentration of its energy under joint mesh refinement. Prove convergence of an outgoing energy measurement to the phase prediction or exhibit a counterexample. A phase normal alone cannot close this stage.

The first four stages target a weak optical calculation. The last two are required to claim deflection of a localized physical signal. A repulsive result, zero effect or obstruction is a valid outcome. Keep the vacuum Maxwell launch distinct from the rotating gravity background throughout.
