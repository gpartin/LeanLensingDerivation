# What must cross a detector for the light measurement to work?

**The equations force a tradeoff between changes in time, changes between neighbors and net transport. The arriving Maxwell wave also rules out one shortcut for using that tradeoff.** Neither result determines the deflection coefficient.

## A bound that includes returns

At the ends of a directed C19 link, let u and a be the transverse χ samples now, and v and b their values at the next step. Write ⟨x,y⟩ = Re(x conjugate(y)). The signed link contribution I from [LinkSquares](LightDeflection/LinkSquares.lean) obeys

    4 I = ⟨(v−u)+(b−a), (b−v)+(a−u)⟩.

Sum both consecutive layer pairs on every update and every crossing link at a chosen plane, with the actual C19 weights. P is the signed carrier energy crossing the plane. T sums |v−u|² + |b−a|². G sums |b−v|² + |a−u|². No backward transfers have been erased. [Transport](LightDeflection/Transport.lean) proves for z ≥ 0

    4 z |P| ≤ z² T + G.

If P is positive and T ≤ B with B positive, take z = 2P/B. Then 4P² ≤ B G. This estimate uses the whole record on one plane and holds for arbitrary interference. P measures one component, so its identification with the entire escaping radiation is still open.

## What the equations add

Use k₀ for Stage2.K, the positive restoring coefficient of the occupied reference state. This is distinct from the gravitational calibration K. For χ transverse amplitude X the native update gives

    k₀ X = 361 (X−Xprevious) + 361 (X−Xnext) + D,
    D = (k₀−local stiffness) X + 2 bonds(pullC).

This keeps the full sixth-power potential, direct spring and χ–Ψ interaction. Let U sum both middle |X|² values per update, and H = (9·361²/4) T + 9 times the sum of the two middle |D|² values, with the same weights. Lean gives k₀² U ≤ H. If P > 0, T ≤ B P, H ≤ L P and G ≤ δ U with B > 0 and δ ≥ 0 then

    4 k₀² ≤ B δ L.

Thus δ cannot approach zero under both uniform cost bounds. These bounds are extra hypotheses. The conclusion does not prohibit passage with a different cost scaling or spatial structure.

## Check against the actual input

For three consecutive transverse samples matching the incident Maxwell solution the update fixes D = (k₀−symbol) X and 2 bonds(pullC) = (local stiffness−symbol) X. Where local stiffness is at least k₀/2, a sufficiently small incident phase increment requires a neighboring force of magnitude at least k₀ |X|/4. This is a requirement on a copied waveform, not a general lower bound on conversion or reflection.

The clean interior of the incoming patch has these samples while its causal neighborhood stays in the patch. At a link with matching endpoints |X|² equals the squared launch amplitude, whereas the exact crossing is proportional to the product of two sines tending to zero. For any fixed L, eventually L times the absolute crossing is smaller than |D|². So even the incoming Maxwell solution fails the local analogue of a bounded drive cost per transported energy. One cannot assume that estimate for the entire transmitted pulse or use this calculation to reject four.

## Verification and scope

Continues [Push balance](PUSH_BALANCE.md) and [Passage rules](PASSAGE_RULES.md) at local 330cf96f23d1d8394564776c45533498a5e6c3d8 plus working tree. Local and refreshed public discovery checked. Reused squareCurrent, Carrier.net, threeSquares, forced, Dynamic.decompose, the Maxwell recurrence and spatial balance, patchMatch and planeCurrent. The populated linear mode derivative does not control the nonlinear interface. No simulation, chosen ray. The incremental owner audit passed for 570 modules including 26 new theorems. All 15 dependency pins were checked separately.
