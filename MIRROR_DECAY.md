# Stage 14n · How fast can the mirrored fields come back together?

## Result for the prepared pulse

The V1 measurement compares three pairs of sites on a fixed six-site screen. Pick one of the three outward directions d and reflect it through the plane containing the launch line at fixed lateral coordinate. The two receivers are i (outward) and m (inward). Keep the reviewed [launch conditions](LEANPOOL.md), with nonzero oscillation and bias, lateral offset at least two, and the second launch site one diagonal step behind the tip.

[MirrorOnset](LightDeflection/MirrorOnset.lean) and [MirrorChecks](LightDeflection/MirrorChecks.lean) track two distinct components of the regulator χ.

* **Axial background, component 2.** In the unspliced point-source history, the magnitude difference |χ₂(i)| − |χ₂(m)| is exactly s [K(m) − K(i)] at every time. Here s is the positive source strength and K is the lattice Green function. This is a positive, time-independent difference. The actual joined history still agrees with the background at these two receivers on layer 2. After the signal arrives we cannot apply the background formula there.
* **Transverse signal, component 0.** At both receivers χ₀ and Ψ₀ vanish on layers 1 and 2. On layer 3 the transverse χ values differ for all sufficiently weak positive sources. After dividing by the same nonzero complex launch factor at the two sites, the real part is larger on the inward side. The sign concerns this phase-aligned projection. It is not an ordering of complex numbers or a claim about every later transfer.

These are statements about the original nonlinear equations. No ray, imposed damping, or trajectory model enters the proof.

### Where the first difference comes from

The two starting snapshots are layers 0 and 1. Layer 2 is the first computed layer, and layer 3 is the second. Let j be the tip, l the first arrival one diagonal step ahead, and h the other intermediate site on the way to i. Let p denote axial Ψ in the gravity background on layer 2. Define the real overlap ⟨u,v⟩ = Re(u conjugate(v)).

    H(i) = ⟨p(i),p(l)⟩ + ⟨p(i),p(h)⟩
    normalized χ reading at i = 2 + H(i)/361
    H′(i) = [2 P₁(i) + P₁(l) + P₁(h)]/2

The normalization divides the complex transverse χ value on layer 3 by g² w χ₀(j,1), where g = 2/361 and w is the weight of the angled step. The prime denotes the derivative in s at zero. P₁ is the earlier derivative of axial matter density, a positive multiple of K at these sites. The shared intermediate site l cancels in the comparison. The other two terms each favor the inward member by the [lattice ordering theorem](LightDeflection/Routes.lean). Thus the normalized difference divided by s approaches a strictly positive constant. This is the rate of change **with source strength at a fixed time**.

## What determines the rate in time?

[MirrorKicks](LightDeflection/MirrorKicks.lean) subtracts the [χ or Ψ acceleration](LightDeflection/Native.lean) at the two sites. Use a local index n starting at layer 1. For either field, let xₙ be component 0 at i minus component 0 at m on layer n+1. Let fₙ be the difference of the corresponding accelerations on layer n+2 multiplied by (1/19)². These complex pushes include both fields and the stencil around each receiver.

    x₀ = x₁ = 0
    xₙ₊₂ − 2 xₙ₊₁ + xₙ = fₙ

[KickMemory](LightDeflection/KickMemory.lean) sums this equation twice. At any cutoff N, using k from 0 to N−1,

    I(N) = Σ fₖ                    total change in speed
    M(N) = Σ (k+1) fₖ              time-weighted change
    xₙ₊₁ − xₙ = I(n)
    xₙ = n I(n) − M(n).

This explains why a small late acceleration alone is inconclusive. Earlier pushes can leave the two sides moving differently. Even if the relative motion stops, the sides may settle at different values.

### A conditional rate and a test that can fail

Suppose |fₙ| ≤ A rⁿ for every n, with 0 ≤ r < 1. Then xₙ approaches zero **if and only if** both I(N) and M(N) approach zero. When they do,

    |xₙ| ≤ A rⁿ / (1−r)².

Each factor 1/(1−r) comes from bounding a remaining tail, first for speed, then for position. We have not assumed the area coupling or the direct χ coupling disappears. The bound on the actual kicks and both cancellations are still to be established.

There is a concrete obstruction for transverse χ. The first kick f₀ equals x₂ and is nonzero. Suppose the gap fades and every later kick satisfies |fₙ| ≤ |f₀| (3/5)ⁿ. Then

    |x₃| = |2 x₂ + f₁| ≥ (2 − 3/5)|x₂| = 1.40 |x₂|
    |x₃| ≤ (3/5)³ |x₂| / (1 − 3/5)² = 1.35 |x₂|.

The bounds contradict each other. Therefore if the gap fades, **at least one later kick exceeds this envelope**. The number 3/5 is a test value chosen to give a strict contradiction. It is a comparison value only. The proof makes no claim of optimality. This result allows a different prefactor or a fast tail that begins later.

## Does this prove sustained inward bending?

No. [Stage 14m](MIRROR_SCREEN.md) bounds the size of each late sideways reading by √(Eₙ Rₙ). Eₙ counts squared mirror differences in the individual pulls and centered field changes for both ends of the measured links. Rₙ counts their activity in the actual history. A net acceleration is a sum of pushes. Bounding that sum does not bound each separate link.

[ScreenThreshold](LightDeflection/ScreenThreshold.lean) gives a quantitative sufficient test for the six-site result. If √(Eₙ Rₙ) ≤ s L rⁿ for every late update throughout one common interval of weak positive strengths and L/(1−r) is strictly below the early inward gain per unit strength, every cumulative reading from update two is inward and its limit is strictly negative. The detector index here starts at the first update after the initial two. Its r need not equal any rate in the field comparison. The general test also permits any summable upper sequence whose sum is smaller than the early inward magnitude.

The actual link bounds remain open. A control constructed from the existing [three-layer orbit](LightDeflection/ReturnOrbit.lean) has a persistent transverse Ψ difference while every component-0 link current is zero. It lies outside the launch family. It rules out deducing the direction of work from a field difference alone for arbitrary free solutions.

The next target is the signed sum of mirrored link pulls paired with the displacements at both ends. The fixed screen does not measure every outgoing crossing. An outgoing angle and Einstein’s coefficient still require the [downstream analysis](TRANSMISSION.md).
