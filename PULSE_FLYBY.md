# Measuring the turn over the whole flyby

20 December 2026 · [Lean proofs](LightDeflection/PulseFlyby.lean)

**We can skip the early sign question.** Two detectors before the source measure the incoming direction. Two after it measure the outgoing direction. A beam can move sideways and still come out parallel. Subtracting directions removes that effect. The sum includes energy crossing back through a detector. We still need to show which direction wins for the populated launch.

## What is measured

- **Lattice fields.** Use the existing Paper 45 v40.5, FlatV37/V3.7 populated χ and Ψ evolution at step 1/19. No change to the source, launch, clock or equations. The four depths are labels a < c < 0 < d < e. The common impact label b is positive. Reflection symmetry is required for the incident preparation.
- **Observer.** At depth t through N updates, Eₜ is the signed net forward carrier reading in the control. Qₜ is the derivative at zero source strength of its transverse first moment about b. Since the control moment vanishes, the derivative of the beam center is Qₜ/Eₜ. All four Eₜ must be positive for a measured turn. Zero denominators in intermediate algebra have no physical interpretation.
- **Physical comparison.** The observable at finite N is the first-order change in incoming direction minus outgoing direction after control subtraction. The derivative is in radians per native source strength. Positive means inward. Calling it the far deflection requires the physical family and limits.

## One sum for the entire record

Write P(z) = (z_c − z_a)/(c − a) − (z_e − z_d)/(e − d). For any four denominators Mₜ let qₜ(k) be the derivative of the signed transverse moment crossing on update k.

    J_M(k) = P(qₜ(k) / Mₜ)
    Θ_N    = P(Qₜ(N) / Eₜ(N)) = sum over k < N of J_{E(N)}(k)

Each term uses its detector's denominator for the whole record. The direction of each update can be unknown. The incoming and outgoing terms are combined before bounding anything. See `derivative`, `direct`, `fieldLaw` and `locked`. These reuse [JointAngle](LightDeflection/JointAngle.lean), [PassageRules](LightDeflection/PassageRules.lean), [OpticalReflection](LightDeflection/OpticalReflection.lean) and [PulseInteractions](LightDeflection/PulseInteractions.lean).

1. For the tandem preparation at j with b = lateral(j), if a ≥ depth(j) + 2(K + 1), the first K sideways terms vanish by finite reach. For K = 3 this needs eight depth labels. The early fields still evolve and their forward readings remain in E. Without clearance the direct sum still works.
2. A displacement constant on each pair plus a common tilt contributes zero. The offsets on the two sides may differ. `full` also gives an exact sum of changes of the measured turn, including normalization updates. `removeDrift` allows a different common tilt at every update.
3. For positive reference totals M, the exact error from fixing denominators is

       Dₜ(N) = Qₜ(N) (Mₜ − Eₜ(N)) / (Eₜ(N) Mₜ)
       Θ_N − sum over k < N of J_M(k) = P(D(N)).

   Only the projected error has to vanish. Individual centers need not settle separately.

## What suffices to pass to unlimited duration

`transfer` gives the equivalence of chronological limits once the readings are eventually valid and P(D) tends to zero. A sufficient condition in `Settles` is that each signed forward stream wₜ has sum Mₜ > 0 in Lean's HasSum sense and that the following nonnegative series converges at each plane.

    sum over k of |wₜ(k)| × (sum over i < k of |qₜ(i)|)

`mixedBound` bounds |Qₜ(N)(Mₜ − Eₜ(N))| by the tail of this series. `wholePulse` then needs only chronological convergence of the combined J_M sum. For an absolutely summable J_M, a partial sum larger than the absolute remaining tail certifies a positive limit and positive readings for every sufficiently late cutoff. `physical` gives an inward control-corrected angle and positive detector readings for sufficiently small positive sources at each such fixed cutoff. The permitted source interval can depend on N.

## Limits of the measurement

`weightedError` gives the exact change in the joint comparison on replacing a finite record by the complete sum under the stated summability assumptions. The matter term cancels in this replacement.

    change = (b/√2) × (sum over k ≥ N of J_M(k) − P(D(N)))

This is the signed error to control along the physical family. Even a vanishing error at fixed b need not vanish after multiplication by growing b. No interchange of differentiation, infinite duration, refinement or far limits has been proved. The sufficient tail conditions and positive margin have not been established for this launch. Neither sustained inward bending nor a coefficient of four follows yet.

## Checks and scope

Local working tree on 284352eb7b57443b422104886e9e9c8839aa8028 with existing unpublished extensions. No new dependencies. Local C19 discovery and cached public records were used. Public coverage has no live refresh. No simulation, altered launch or imposed ray equation.
