# Can the signed wave response give four?

**Open.** [SignedCoefficient.lean](LightDeflection/SignedCoefficient.lean) works with the actual finite measurement. The results below keep all four plane normalizations and returns up to each record cutoff. They do not establish that the recorded crossings identify escaping Maxwell radiation.

Write B for the positive impact label. At absolute depth k take the signed sum of the mirrored C19 source contrasts times their actual four-plane responses from [PulseDistance.kernel](LightDeflection/PulseDistance.lean). Divide by the positive weight

    w(k) = F((k+1)/B) − F(k/B)     F(z) = z / √(1+z²).

Call the result R(k). This removes a geometric weight from the sum. It does not assume propagation on any path. Both signs of depth enter, and depth zero enters once. R is a sensitivity to changing the initial fields, not light energy. Neither R nor its sign is set by the weight.

## Exact calculation

For any D covering the finite spatial response, exactBeam and fixedProbe give

    X = Σ[k < D] w(k) R(k)
    X − A = X − (lateral(l)+1)² (stationary(m+N)−stationary(m))/N × (legTime/rate)².

The second line uses the unpushed two-site preparation l, amplitude a and observation window from m through m+N. The stationary terms are measured current derivatives from [PairReflection](LightDeflection/PairReflection.lean). The optical observation cutoff is independent of N. A is the corresponding finite Passage.timed reading. The observed ratio is 4X/A when aligned, smooth and A positive.

## What the wave must supply

Let S(m) = Σ[k < m] R(k). The weights decrease and sum to F(D/B). Summation by parts bounds the contribution of any signed excess S(m)−mG ≤ E for every m ≤ D by E/B. This holds even if the sum of the absolute contributions is large. The lower bound follows with reversed signs.

* **Necessary.** For any 0 < c < 1, a ratio tending to four with positive limiting A forces at least one m on each sufficiently late record with S(m) > c A (B+m)/2. This uses no assumption on the size of the spatial support. Meeting the threshold is insufficient to prove four.
* **Sufficient.** If D/B grows without bound and every |S(m)−mA| is at most E with E/B tending to zero, four follows with the same positive independent calibration.
* **Exclusion.** Under the same coverage and scale conditions, an upper slope strictly below the limiting A or a lower slope strictly above it, with only a sublinear allowance, excludes four. No alternate coefficient needs to be assumed.

The missing step is to determine the signed growth for the evolved fields and to establish the long-window calibration on the same physical family. The initial source gradient controls the weight, not the signed response. The common physical signal, order of refinement, passage and far limits remain required. No simulation, changed probe or exchange of limits was used.
