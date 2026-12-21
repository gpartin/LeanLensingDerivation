# Can the verified moving wave serve as the gravity probe?

19 December 2026 · [Lean source](LightDeflection/MetricTransfer.lean) · [Original travel result](MOTION_REUSE.md)

**The wave moves, but copying it unchanged does not produce the positive excess charge used to calibrate gravity.** Its charge is positive when counted by itself. The material it replaces in the reference experiment carries far more charge. This matters because the lensing experiment subtracts that reference at each site. The sign here belongs to the conserved matter-phase charge. It says nothing by itself about the sign of gravitational mass or electric charge.

## 1. What survives the change of surroundings?

Start with the original 9 × 3 × 3 solution. Reduce each infinite lattice coordinate modulo the corresponding side length. The neighbor map and both force rows commute with this operation (`neighbor`, `liftLap`, `liftStep`). This gives the repeating train on the infinite lattice.

Copy only two initial layers on a finite patch. Outside, put the populated point history with source strength s. Then evolve once from those layers without resetting either field. Every observation whose entire backward stencil fits in the patch agrees exactly with the original train. In particular, `shifted` transfers the one-site shift after 53 updates of both χ and matter charge. This applies to any covered block. Increasing the guaranteed time can require enlarging the initial patch. The resulting family is not a single isolated wave.

The same argument gives `noForceReading`. The signed matter current on each protected link is independent of s. Derivatives of that current vanish until an influence from outside can arrive. The detector sees the original wave during the protected interval. It cannot use this agreement alone to measure a force from the exterior.

## 2. What does it replace?

Use the native time-link charge Q = 19 Im Σ conjugate(Ψₙ) Ψₙ₊₁ in both experiments. This includes the original factor of 19 from the time step. At zero source, `ambient` and `ambientFloor` give

    Q_background = 19 × bath × S > 952 per site.

Here bath is the matter density and S the sine of its phase advance. The archived certificate gives positive charges summing to less than 259.07 across the entire box. Thus every replaced site loses more than 692 units of charge relative to the reference. Even the lowest regulator magnitude of the train exceeds 16.5. The reference magnitude is below 16, so this is a local dip inside a region raised above its surroundings.

For any patch A, `wrongSign` bounds the signed excess over the entire disturbed region at every later time by −692 times the number of initial patch sites. This remains true after the boundary affects the motion. Redistribution could create a positive core only with compensating negative charge elsewhere. The total cannot equal the positive two-site preparation (`notPair`).

### The plane balance

Let D be a receiving region, P its disjoint adjacent nine-site plane, and J the signed influx across the **entire** boundary of D for 53 ticks. Write H for charge above the control. An exact left shift of the excess across the cut would give H_final(D) = H_initial(D ∪ P) when the far boundary and sides do not contribute. In general, the exact difference is

    H_final(D) − H_initial(D ∪ P) = J − Q_raw(P) + 9 Q_background.

The archive has Q₀ − J₀ between 7.6379 and 7.6380 for every offset. The sum of the absolute shift error, the change in raw plane charge from Q₀ and the change in total influx from J₀ must therefore exceed 8560 (`cutGap`). This quantifies how much the balance must change. It does not equate the periodic cut with an open-boundary measurement.

## 3. Can the wave keep the background matter?

Retain the original transverse Ψ component and axial χ, then put the local background Ψ back along χ. This restores the wave's positive excess charge on the initial time link, and its first signed current stays the same. But the next update changes. If p(s,i) is the local background matter density, the two original nonzero components obey

    Ψ_mixed(2,i)[0] = Ψ_wave(2,i)[0] − p(s,i)/361 × Ψ_wave(1,i)[0]
    χ_mixed(2,i)[2] = χ_wave(2,i)[2] − p(s,i)/361 × χ_wave(1,i)[2].

At zero source the multiplier lies between 0.173 and 0.178. It multiplies the prior component, so this is not a percentage loss of energy. The transverse correction holds for every phase of the added axial field. A nonzero axial addition cannot leave the entire original transverse solution intact (`cannotRetain`).

The derivative of the multiplier with respect to source strength is strictly larger at the inner site of the radial pair (`stronger`). This describes a local change in the restoring force. It does not determine which way the charge center accelerates. The new fields must evolve together.

## Scope and reproducibility

The current Lean module proves implications from the explicitly listed `Certified` hypotheses plus polarization and nonvanishing matter where used. The archived Metric checkout at `50ac8321348909bf406e0540e7e38e6355767a3f` supplies the periodic input. Its `PeriodicProfile.translate`, `measuredCharge`, `conserved`, `Profile.forceRows` and `Travel.carriesCharge` use the same 1/19 update. The archive's scalar laplacian uses twice the opposite difference to the lensing stencil. The factors −2 in the native force restore that convention. The finite root argument in travel/PROOF.md includes external integer checks. The old toolchain is separate. The Lean kernel in the current project does not independently certify existence of that root.

Run `python -B -S check_metric_transfer.py <Metric-research-checkout>` with the original .lake/final-profile.bin in that checkout. The checker verifies the pinned revision, replays the root and cut certificates, runs the four negative and consistency tests and checks charge, nonvanishing transverse matter and χ bounds for 477 offsets on nine sites. Run `python -X utf8 verify.py --old`, `python -X utf8 check_pins.py` separately for the consuming project.

No simulation, altered launch, changed dependency or claim of an electron identification. The two tests distinguish what can be imported from what must be rederived. The positive slow-matter calibration and the coefficient remain open.

The local incremental environment audit passed on 578 modules including 40 new theorems. All 15 revision pins passed separately. The external root, cut and site checks and four certificate tests passed.
