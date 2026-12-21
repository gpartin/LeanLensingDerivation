# Does the surplus survive refinement?

[S1 and S2](PULSE_RULES.md) · [Signed work balance](SPRING_WORK.md)

**The first arrival cannot carry a lasting surplus by itself.** Even if we follow the front forever, adding each new layer's first reading gives a total that tends to zero as we refine the lattice. This rules out a common positive floor for all records starting at contact. It leaves the rest of the pulse undecided. A layer can receive more energy after its first reading.

The proofs below remove the first arrival exactly from the question of sustained kinetic energy. They also bound what repeated force contributions and signed transfer would guarantee. The required lower bounds for the actual later fields have yet to be established.

## Preparation and measurement

The discrete calculation uses the source-free populated v40.5 launch `testShot 76 n`. The two receivers are at m = n and m = 2n, with stencil depth z = 2m. Both observe through update N = 76n. Here n is the refinement index. The clock step in the native recurrence is 1/19. The factor 1/n in the record is the [mesh weight](LightDeflection/PulseArrival.lean). It is independent of this clock step.

The [exact depth reduction](LightDeflection/DepthUpdate.lean) retains the 19-point stencil, including the six face and twelve edge neighbors. For a depth profile f its positive spatial operator is

    Lf(z) = 18 f(z) − 8 [f(z−1) + f(z+1)] − f(z−2) − f(z+2).

The original coupled equations advance both complex vector fields. The [station reduction](LightDeflection/LineRecord.lean) identifies the finite shot with this recurrence in its protected region. The result for arbitrarily distant first arrivals uses the same planar history with a sufficiently wide aperture at each depth. It makes no claim about an arbitrarily long run of a single fixed finite aperture.

Write xⱼ and yⱼ for the transverse components of χ and Ψ at one layer after j native updates. The [previous work identity](LightDeflection/PayStation.lean) gives

    Kₖ = (361/2) (|xₖ₊₁ − xₖ|² + |yₖ₊₁ − yₖ|²)
       = cumulative direct χ spring work − cumulative net field withdrawal.

The withdrawal includes energy returned by the surrounding fields with the opposite sign. K is the retained transverse kinetic part. Total field energy, the receiver's intensity and signed propagation have separate definitions.

## What disappears unconditionally

At first contact with depth 2k both earlier transverse components are zero. [FloorFront](LightDeflection/FloorFront.lean) extends the two-component first-arrival bound to every k ≥ 1. Denote this reading by Eₖ and put Aₖ = (361/2) 400⁻ᵏ. For each n > 0,

    0 < Eₖ ≤ Aₖ,
    sum from k=m to J−1 of Eₖ ≤ (400/399) (Aₘ − A(J)),    J ≥ m ≥ 1.

Each further allowance is 1/400 of the last. [FloorSum](LightDeflection/FloorSum.lean) proves the bound uniformly in J. At contact every exterior layer beyond the receiver is still quiet. Consequently the entire exterior surplus at that instant is Eₘ. For any proposed positive floor and all sufficiently large n, this particular instant violates it at both stations.

Could large transfers cancel to leave this tiny difference? [FloorFields](LightDeflection/FloorFields.lean) proves that if Wₖ and Tₖ are the respective cumulative signed spring work and net field withdrawal at the instant of first contact with depth 2k, then

    sum from k=m+1 to J of (|Wₖ| + |Tₖ|) ≤ (800/399) Aₘ.

This bounds the two cumulative terms separately at the moving front. It does not bound each individual field interaction behind the front. At first contact [the direct signed flow is zero](LightDeflection/CutArrival.lean) even where total cut flow is positive.

## What must survive in the later pulse

At a fixed receiver let qₖ be the spring work plus signed supply during update k. By [paidStep](LightDeflection/PayLaw.lean), qₖ = Kₖ₊₁ − Kₖ. Define

    M = (1/n) sum from k=0 to N of Kₖ,
    R = (1/n) sum from k=m to N−1 of (N−k) qₖ.

Work that enters early contributes to more readings. If the fields take it back later, that later withdrawal removes the remaining contributions. [FloorInterior](LightDeflection/FloorInterior.lean) proves the exact finite identity

    M − R = ((N+1−m)/n) Eₘ,      0 ≤ M − R ≤ 76 Eₘ.

Thus M has a fixed eventual positive lower bound **if and only if** R does. No assumption of a limit or of a constant sign of qₖ enters this result. In particular merely retaining the first reading at every subsequent update is insufficient. [FloorMean](LightDeflection/FloorMean.lean) proves M ≤ 722 times the scaled collected intensity. By [prefixGone](LightDeflection/LateWeight.lean), a positive floor for M would imply a positive later intensity. The converse need not follow from this inequality.

## How to test S1 without counting free oscillation

The populated reference oscillators use the existing rotations α for χ and β for Ψ. At each step take the actual last two field values. For either component u with rotation w, the free prediction for its next change is

    d₀ = (w + conjugate(w)) uₖ₊₁ − uₖ − uₖ₊₁.

Let v₀ be the Euclidean length of the pair of predicted changes and v the corresponding length of the two actual changes. These are local field changes per update, distinct from a pulse speed. [FloorRest](LightDeflection/FloorRest.lean) uses the existing residual [force recurrence](LightDeflection/MatchGuard.lean) to prove v² = 2 Kₖ₊₁/361 and v − v₀ ≤ Fₖ, the sum of the two residual force magnitudes.

    H = (1/n) sum from k=m to N−1 of min(1, max(0,v−v₀)²).

A single large reading can contribute at most 1/n. [FloorCount](LightDeflection/FloorCount.lean) proves (361/2) H ≤ M and H ≤ 76 b² + count(Fₖ ≥ b)/n for every b > 0. If H ≥ c > 0 eventually, choose b = √(c/152). [FloorPulse](LightDeflection/FloorPulse.lean) gives S1 with at least cn/2 qualifying updates and later intensity eventually above any fixed target below c/4. This is sufficient. A force can also rotate a field without increasing v.

## How to test S2 with the same record

Use the [existing signed cut variables](LightDeflection/TravelLink.lean). Write P for the sum of alignments of the two-step χ change with the incoming contrast, L for the sum of squared contrast magnitudes, B for the endpoint debit and O for the other signed flow. The sums run over k = 0 through N−1.

    S2 holds exactly when P > B + max(0,−O).
    G = max(0, P − max(0, B + max(0,−O))).
    D = G²/(n L), with D = 0 when L = 0.

[FloorSwing](LightDeflection/FloorSwing.lean) bounds P² by (8/361) L times the sum of K. [FloorDirection](LightDeflection/FloorDirection.lean) therefore gives (361/8) D ≤ M. D > 0 implies both S2 signs. The reverse implication may fail when a favorable endpoint supplies the sign. If D ≥ d > 0 eventually, the later scaled intensity eventually exceeds every target below d/16. This route does not establish the S1 kick count. A floor for H and strict positivity of D together would establish both tests.

## Scope and reuse

These are native discrete identities and bounds. The receiver records still require a separate identification with transported radiation. No continuum light speed, gravitational bending or deflection coefficient follows. No simulation was used.

The calculation reuses the local lensing work at 330cf96f plus [the signed work proofs](SPRING_WORK.md) and the [locked dependencies](lake-manifest.json), including C19Core 256162ba, Metric baecb6ed and Maxwell 8ba1c40f. A local isolated copy preserves the Metric pin. The Dark Matter regional surplus concerns another preparation and a finite interval. The Lorentz paired-phase limit and the Dark Energy finite-budget estimate do not provide the missing uniform lower bound for these receiver histories.

The remaining question is whether the actual later χ and Ψ satisfy these inequalities with a positive margin at both receivers, or admit a different direct proof of transmission. The front estimates alone cannot settle that question.
