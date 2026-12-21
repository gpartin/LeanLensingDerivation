# What reaches a downstream detector?

A detector outside the Maxwell launch sees a nonzero transverse field at every finite distance along the leading diagonal. Its guaranteed sensitivity requirement worsens exponentially. **Whether a fixed fraction of the launch amplitude arrives at a speed bounded away from zero remains open.** We can now test that question using the later forces alone, with the same deadline on the detector’s χ clock.

This follows [entrance timing](ENTRANCE_TIMING.md). The equations are Paper 45 v40.5 / FlatV37 with directed C19 area bonds and the full χ spring. All arguments use Lean, with no simulation, prescribed ray, adjustment to the action or GR input.

## Detector and timing convention

Use the existing finite [Maxwell packet](LightDeflection/Packet.lean) with an illuminated site j on the cut. The populated side uses the [point history](LightDeflection/Point.lean) at zero source strength. This retains nonzero axial matter. Let m ≥ 1 be the number of forward diagonal links from j to station i. The station starts outside the illumination. For a refinement sequence the launch amplitude, finite patch, pitch and position may vary. They must be selected independently of the desired result.

Each site stores the complex three-component fields χ and Ψ on successive layers. A detector compares their transverse component 0 against the initially axial exterior. In [PulseStation](LightDeflection/PulseStation.lean) its reading and local time at sample N are

    R(N) = |χ₀(i,N+1)| + |Ψ₀(i,N+1)|
    T(N) = h ∑_{k=1}^N √density(χ(i,k)) / 19,    h = 1/19.

Here subscript 0 is a component index. The symbol A below means the absolute launch amplitude. We use a threshold δA with a single δ > 0 for all sufficiently large m. This models fixed absolute sensitivity when A is fixed. If A varies, sensitivity is relative. R is a two-field amplitude measurement. A χ-only electromagnetic detector, net transmitted energy and a unique pulse velocity require additional results.

## 1. A first arrival that cannot disappear completely

[FrontFloor](LightDeflection/FrontFloor.lean) inverts the two transverse equations of [Arrival](LightDeflection/Edge.lean). The receiving Ψ bounds the incoming area. That area and the receiving χ bound the previous χ. The preceding site's axial χ then bounds the previous Ψ. [Contact](LightDeflection/Contact.lean) treats the first step separately because the launch can have arbitrarily small nonzero axial bias. Thereafter the axial χ magnitude at contact is at least 13. Combining this estimate with [spot](LightDeflection/Tip.lean) gives

    R(N) = 0 for N < m
    (1/3000)^m ≤ R(m)/A ≤ (1/20)^m.

The constants give conservative bounds. The exact decay rate could lie between them. [StationClock](LightDeflection/StationClock.lean) proves first threshold crossing at m for any 0 < δ ≤ (1/3000)^m. At that crossing T(m) = h m χref/19, using the actual local clock through the last undisturbed layer. Thus a progressively more sensitive detector can time the front. At any fixed δ, the upper bound eventually excludes it. This does not imply a macroscopic delay. The next update could matter.

## 2. Isolate the part of the signal that can survive

Use the populated χ and Ψ rotations α and β from [OccupiedLaunch](LightDeflection/OccupiedLaunch.lean). For either field set x(k) to component 0 at the station and z to its rotation. Let O be the on-site force and P the corresponding neighbor pull from the existing [force decomposition](LightDeflection/Work.lean). At layer k+1 define

    f(k) = [2 − z − conjugate(z)] x(k+1)
           + h² [O(i) + 2 ∑_d w_d (P(i,i+d) − P(i,i))].

The equation x(k+2) = (z + conjugate(z)) x(k+1) − x(k) + f(k) is exact. All 18 neighbors, both fields and the nonlinear on-site terms remain in f. No assumption that the packet obeys a homogeneous linear wave equation enters [ReceiverDrive](LightDeflection/ReceiverDrive.lean).

[PulseMix](LightDeflection/PulseMix.lean) sums the recurrence from the two silent layers. For each field, separate the two directions of phase rotation. [WakeScore](LightDeflection/WakeScore.lean) removes the entire prefix through first contact before taking magnitudes. With fχ and fΨ the two computed drives, define

    D(z,f) = |∑_{k=m}^{N−1} conjugate(z)^(k+1) f(k)|
    W(N)   = D(α,fχ) + D(conjugate(α),fχ)
           + D(β,fΨ) + D(conjugate(β),fΨ).

Contributions can cancel inside each sum. Taking absolute values before adding the individual kicks would lose this information. For N ≥ m the exact comparison is

    0.4 R(N) ≤ W(N) + 2 (1/20)^m A
    W(N) ≤ 2 [R(N−1) + R(N)] + 2 (1/20)^m A.

The first arrival contributes at most the exponentially small error, even if the deadline is very late.

## 3. What would settle positive-speed detection?

[ClockTest.thresholdTest](LightDeflection/ClockTest.lean) proves an equivalence for any chosen deadline B(m). If R reaches δA by that deadline for all sufficiently large m, then W reaches (δ/4)A by the same deadline. Conversely, W reaching δA guarantees R reaches (δ/5)A by that deadline. The reverse direction can use either of two consecutive readings. Monotonicity of T keeps both within the time budget.

For independent positive length L(m) and clock conversion a(m), set B(m) = L(m)/(v a(m)). The theorem speedTest transfers the existence of some fixed positive speed floor v and positive threshold between these measurements. The equivalence is algebraic for arbitrary supplied scales. Its physical interpretation needs a calibrated ruler and clock in the same frame. Site count alone supplies neither. Even a speed floor would still leave reproducibility and convergence to a specific c∞ to check.

## 4. Which weak contributions can add up?

For the incident temporal factor w, measure the variation of a drive after removing that rotation.

    V(f) = |f(m)| + |f(N)| + ∑_{k=m}^{N−1} |f(k+1) − w f(k)|.

[Oscillation](LightDeflection/Oscillation.lean) proves |z−w| D(z,f) ≤ V(f) by discrete summation by parts. This bound has no separate multiplier for the number of updates. [SlowKick](LightDeflection/SlowKick.lean) gives 0.3 W ≤ 2 [V(fχ)+V(fΨ)] for sufficiently small incident pitch. [BandTest](LightDeflection/BandTest.lean) gives the analogous bound with 0.039 for every diagonal symbol at most 22, including the earlier π/3 carrier.

Consequently a force with vanishing relative endpoints and vanishing total relative change after removing the incident rotation, uniformly through the deadline, cannot sustain detection in this band. Small individual kicks alone do not imply that condition. Conversely, a fixed positive fraction in just the signed real projection of the later α sum suffices for detection. These are conditional tests. Neither hypothesis has been established for the transmitted packet.

## Remaining issue

The exact force sums still depend on the evolving fields. The result reduces the question to an estimate, without solving that estimate. For the specified incoming family we need a lower bound on the later coherent response at a remote station within a finite physical travel time, or a uniform decay bound that excludes it. A response confined to a separately prepared populated mode or a global projection over the illuminated region cannot supply the local bound. The comparison remains open.
