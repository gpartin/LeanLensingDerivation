# What the coupled fields prove at the two receivers

[Four tests](PULSE_RULES.md) · [Receiver preparation](RECIPROCAL_SIGNAL.md)

The first disturbance passes the plane with positive net transverse χ transfer for receiver indices m ≥ 2. Its accumulated direct contribution at the sampled site is exactly zero through that update. The first clock reading converges at both stations. These facts constrain the start and end of each recording. They leave the accumulated signal between them undetermined.

This continues V405-LENSING-PULSE-RULES. All claims below concern the v40.5 centered C19 equations on the source-free **populated** control. The fixed preparation is testShot 76 n with unit launch, n > 0, pitch 1/n, time step h = 1/19 and last recorded index N = 76n. A is at m = n and B at m = 2n. Their depth coordinates are z = 2m. Sample k reads layer k+1. A force at k advances the state to layer k+2. This difference of one determines which force produced the first reading.

## S1 · Is the receiver still being driven?

[ForceStart](LightDeflection/ForceStart.lean) uses the existing cone and [driven recurrence](LightDeflection/ReceiverDrive.lean). Write Fₖ = |chiDriveₖ| + |psiDriveₖ| for the residual drive at m. Before the first arrival both transverse samples feeding the update vanish. Thus

    k + 1 < m      Fₖ = 0
    k + 1 = m      Fₖ = read(m,m),     (1/3000)ᵐ ≤ Fₖ ≤ (1/20)ᵐ.

The first response is real, but becomes exponentially small with distance in lattice units. Its force at k = m−1 lies outside the S1 sum over m ≤ k < 76n.

There is also a simplification valid throughout the window. [PlanarLine](LightDeflection/PlanarLine.lean) proves by two-step induction that component 1 of each field stays zero in the exact depth recurrence. The existing finite-aperture comparison transports this fact to the receivers for the guarded times. It leaves two complex components per field, transverse 0 and axial 2. The wedge can still be nonzero.

[AreaRemoval](LightDeflection/AreaRemoval.lean) multiplies the two transverse drives by the conjugates of the respective axial fields and adds them. In this one projection the common area interaction cancels separately on each bond. With U denoting the resulting sum,

    U = conj(χ₂) chiDrive + conj(Ψ₂) psiDrive
      = conj(χ₂) (χ restoring residual + χ spring) + conj(Ψ₂) (Ψ restoring residual)
    |U| ≤ max(|χ₂|, |Ψ₂|) Fₖ.

The on-site terms retain their nonlinear field dependence. There is no division by a possibly zero weight. The area force remains present in each separate update and affects the history. S1 still needs a positive lower bound uniform in n on the post-contact drive, for example at least c n kicks of size b with fixed b,c > 0 at each receiver. Cancellation can make U small even if Fₖ is large.

## S2 · Which way did the first disturbance go?

Let C and P be transverse χ and Ψ at the predecessor's first contact. Let r and p be axial χ and Ψ at the next site just before its arrival. Write w = C Ψ₂ − χ₂ P at the predecessor and γ = 2/361. The [existing arrival recurrence](LightDeflection/TipChain.lean) gives the next leading values

    C′ = γ (C + conj(p) w/361)
    P′ = −γ conj(r) w/361.

The seed has P = 0 and w = 0. At subsequent contacts, the axial matter component at the predecessor equals p by uniformity of the ambient solution. Consequently |p C − w| ≤ 19 |C| propagates from |P| ≤ |C| and the existing axial bound. [TipAlgebra](LightDeflection/TipAlgebra.lean) expands the complex products. In particular,

    Re(C′ conj(C)) = γ ( |C|² + (|p C + w|² − |p C − w|²)/(4·361) ).

[TipDominance](LightDeflection/TipDominance.lean) closes the induction using the existing signal and attenuation bounds. For every step along this leading chain,

    |P′| ≤ |C′|,    Re(C′ conj(C)) ≥ (3/722)|C|² > 0,    100 |C′|² ≤ |C|².

Consecutive first responses have a positive projection on each other, even while their squared amplitudes fall rapidly. No phase alignment is assumed behind the front.

[TipPlane](LightDeflection/TipPlane.lean) shows that the sum of aligned terms through update m−1 equals the positive endpoint term exactly. [CutArrival](LightDeflection/CutArrival.lean) uses the full plane balance and [bypass calculation](LightDeflection/SkipStart.lean). For 2 ≤ m ≤ 2n,

    cumulative direct contribution = 0
    cumulative net cut transfer ≥ |C|²/5 > 0.

Here C is the preceding contact at m−1. The lower bound comes from edgeLower and the nonnegative bypass in contactFlow. The two-site stencil can cross a plane without its contribution appearing in the direct term at the sampled site. This is a signed transverse carrier calculation. It does not identify the entire electromagnetic energy. S2 requires **both** signs to be strictly positive at N. Any positive cumulative direct contribution must come from updates k ≥ m.

## T1 · Do the two records give repeatable timing?

[TipRadius](LightDeflection/TipRadius.lean) subtracts the populated axial χ history at first contact. The complex difference is exactly γᵐ times its seed value. The local clock depends on both components. At any guarded sample with j ≥ 0 updates since contact,

    tick(m,j) = √(|χ₀|² + |χ₂|²)/361.

Here subscripts on field components are indices. The vacuum normalization is 19. Write G = χref/361 for the populated reference tick, which also equals the scaled first-arrival gap between stations. [ContactClock](LightDeflection/ContactClock.lean) gives

    |tick(m,0) − G| ≤ (36/361)(1/20)ᵐ.

Both first ticks therefore approach the same G. Timing the whole pulse requires weighting each tick by the fraction of recorded intensity still to arrive strictly after that tick. Call this product Hₘ(j), and write dₙ(j) = H₂ₙ(j) − Hₙ(j). It depends on the rest of the record even at j = 0.

[OpeningTick](LightDeflection/OpeningTick.lean) proves |dₙ(0)| ≤ 1. On the common grid of resolutions n and r, the contribution of the first min(n,r) cells to the absolute comparison is at most 2/r. [EndMesh](LightDeflection/EndMesh.lean) removes the final block [75nr,76nr) exactly. In [74nr,75nr) only the near records enter the comparison. T1 still needs the integral of the absolute discrepancy across the remaining cells to vanish for every sufficiently fine pair.

## T2 · Does the timing margin stay positive?

The last recorded sample is N for both stations. The far receiver therefore has 74n updates after contact and the near receiver has 75n. These are recording limits. No physical shutoff is assumed. [EndTicks](LightDeflection/EndTicks.lean) gives the exact adverse contribution

    Aₙ = (1/n) Σ_{0 ≤ j < 74n} max(0,−dₙ(j))
       + (1/n) Σ_{74n ≤ j < 75n} Hₙ(j).

The contribution of j = 0 tends to zero. The second term is nonnegative and cannot be dropped from an upper bound. The full sum must stay below G by a fixed margin for T2. The cutoff identity gives no such margin on its own.

## Reuse and limits

The [project manifest](lake-manifest.json) fixes C19Core at 256162ba4119650411258c4776638458ad21a481, LeanGravityDerivation at dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, LeanMetricDerivation at baecb6ed73140d018e817291b609d29e85c48594 and LeanMaxwellDerivation at 8ba1c40fa36fa88d01a8c658680f2f33d920c64f. This calculation reuses the existing preparation, populated reference bounds, first-contact update, C19 cone, [depth compression](LightDeflection/DepthUpdate.lean), [plane balance](LightDeflection/CutTrace.lean) and [time comparison](LightDeflection/TimeMesh.lean). It adds no dependency.

The vacuum Maxwell solution, a prepared transit in a different history, and a clock bridge assuming a limiting signal cannot establish these four estimates for this same populated launch. Likewise, a fixed-time far-field obstruction does not address the coupled limit of distance and duration used here. The next unresolved estimate is force accumulation after first contact. The proof would have to control contributions from several predecessors, both fields and the on-site terms over a growing number of updates. Repeating the single-predecessor argument there would silently discard terms from the equations.

No simulations, adjusted cutoffs, fitted speed or assumed limiting pulse were used. No sustained signal, operational physical speed or lensing coefficient follows yet.
