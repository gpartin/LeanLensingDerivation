# How the finite Maxwell pulse enters the populated region

[Lean check](Checks/PulseEntry.lean) · [Frequency](CLOCK_FREQUENCY.md) · [Two patterns](BEAM_CHANNELS.md)

## First two crossings

The experiment uses the original two-site launch, both fields, the populated background and the native step 1/19. The contact calculation applies to the central leading chain. It follows the front across two successive sites.

Write u for the transverse χ at the foremost launch site on layer 1 and g = 2/361. On layer 2 at the next site, χ has transverse amplitude c = gu and transverse Ψ is still zero. The background already has an axial Ψ component P there. The area term is cP, so it can excite Ψ on the next step. At the next site let Q and R denote the background axial Ψ and χ on layer 2. The exact layer-3 amplitudes are

    χ₃ = gc (1 + conjugate(Q) P / 361)
    Ψ₃ = −gc conjugate(R) P / 361.

Theorem `entry` proves this for the actual tandem preparation for every source in the admitted background family. In particular Ψ₃ is nonzero. Theorem `conversion` gives the uniform control result after removing the relative background rotation. The transverse components point in opposite directions and the magnitude ratio is

    ρ = radius₀ pop₀ / (361 + pop₀²),     0.27 < ρ < 0.29.

Theorem `redistribution` uses the two reference polarization coordinates at pitch π/3. With a and b the low and high polarization ratios, the high coordinate divided by the local χ amplitude changes from a/(a−b) to (a+ρ)/(a−b). It grows by a factor greater than 3.7 while staying below 1%. This is a normalized coordinate at the front. Neither an energy fraction nor an increase in the absolute amplitude follows.

## How much keeps the launch rhythm?

The previous [frequency check](CLOCK_FREQUENCY.md) excludes an unchanged single bulk tone. It leaves open a driven response at the launch frequency. To isolate that response, multiply the transverse χ on layer n+1 by the inverse of the incident time rotation to the nth power, then sum from n = 0 through N−1. Call this complex sum A. A matching wave adds in phase. Other frequencies can contribute over a finite window. This is a comparison in native update time. The separate clock calculation governs rates observed by inhabitants.

With K the populated reference restoring coefficient, the exact identity `balance` is

    (K + 26) Aᵢ = 2 Σ_d w_d A_(i+d) + Sᵢ
    Sᵢ = summed interaction − 361 (final endpoint − initial endpoint).

The interaction includes the full directed χ–Ψ area force and the difference between the actual local restoring coefficient and K. The endpoint uses two successive layers. The initial endpoint vanishes ahead of the prepared sites. The final one stays in the equation, even when light can return. The 26 comes from the 48 total neighbor weight after doubling, less the incident dispersion value 22.

Lean proves 81 < K+26 < 82. Each spatial substitution of neighboring amplitudes therefore has maximum norm gain below 48/81 < 3/5. For a site more than 2k depth indices ahead of the launch, `transition` proves

    |Aᵢ| ≤ (3/5)^k B + E/33.

B is the finite sum of |A| over the reachable sites. E bounds the combined interaction and endpoint term over populated sites. Theorem `necessary` gives a test without assuming E. If |Aᵢ| exceeds the first term by more than δ ≥ 0, then some populated site has |S| > 33δ. This estimate holds with the actual measured interaction and endpoints retained. It does not say the beam loses 40% of its power per site. B can grow with the record, and the interaction itself depends on the launch.

## What this gives the lensing calculation

Take differences of successive records to retain every time sample. Differentiate the resulting source at zero gravitational strength. Theorems `responseEq`, `spatialError` and `allLayers` show that successive spatial substitutions recover the full transverse response at each fixed layer. `fourReceivers` carries that convergence through the original signed incoming-minus-outgoing measurement with its four separate control energies. A physical reading still requires positive net energy on those planes.

The convergence parameter is spatial inversion order for fixed finite data. It is independent of time, lattice refinement and impact distance. The source contains the evolving fields and final layers, so reconstructing the measurement still depends on knowing them. The full-pulse response depends on the net signed contribution of these terms as the whole pulse escapes. Neither the direction of the complete pulse nor a large-impact coefficient of 4 follows from the leading transition.

Run `lake env lean Checks/PulseEntry.lean` after building the prior local checks. The file is separate from the existing root audit.
