# Timing the Maxwell entrance

**The entrance has a measurable phase speed of √12 in Maxwell coordinates. The speed of a transmitted signal in the populated reference remains open.** All results use the Paper 45 v40.5 / FlatV37 directed C19 area and spring update, h = 1/19. These are analytic Lean results. No simulations or assumed ray paths enter.

## What can be measured

Each lattice site stores complex Ψ and χ, with consecutive layers giving the input to the centered update. A receiver can compare χ samples, accumulate its χ clock and look for a change relative to the source-free background. The continuum interpretation depends on which signal it tracks and how it measures separation.

| Reading | Result | Scope |
| --- | --- | --- |
| Motion of a phase mark on the incident wave | √12 in the refinement limit | Finite launch, both stations initially illuminated, Maxwell coordinate baseline |
| Earliest transverse field at a downstream station | Vanishes relative to the launch amplitude with depth | Exact packet, axial bath, leading path with an illuminated ancestor |
| Group speed of either forward transverse branch | Goes to zero at shrinking spatial phase increment | Uniform populated linearization and a locally differentiable dispersion branch |
| Arrival of the transmitted pulse at a fixed measured distance | Open | Needed to identify the reference speed c∞ |

## 1. Read the incoming wave directly

[EntranceRead](LightDeflection/EntranceRead.lean) reuses [packet evolution](LightDeflection/Packet.lean), locality and the pinned Maxwell native wave. If the stencil dependencies lie inside the incident patch and upstream of the cut, the two observed layers agree exactly with the plane wave. Let z be χ component 0, u the nonzero launch amplitude, ε the spatial phase increment per unit depth and θ the phase advance per native update. A backward diagonal link spans two depth increments.

    T = Im(z_k(i) conj(z_{k+1}(i)))   = u² sin θ
    X = Im(z_k(i) conj(z_k(back i)))  = u² sin(2ε)
    √2 T / (h X) → √12

[TimingLimit.launchLimit](LightDeflection/TimingLimit.lean) proves the limit even for the original two-site launch at the initial layer. It uses θ/(εh) → √24 from Maxwell sampling. Amplitude cancels algebraically. This says nothing about noise or the size of the received field after crossing.

## 2. Time the same phase mark at a second station

For a finite observation interval use a wider finite preparation. Take ε = 1/n and place the receiver i at n forward diagonal links from j. This assigns the separation √2 in Maxwell coordinates. Prepare j and the 19n-step dependency region of the receiver pair. Place the cut 38n depth units ahead of i. These choices are independent of source strength. The enlarged patch excludes boundary effects through the observation window.

[MarkedEntrance](LightDeflection/MarkedEntrance.lean) defines detection as the first nonpositive reading of

    Im(z_k(i) conj(z_0(j))) = u² sin(2 − k θ_n).

The initial difference is 2 radians, below π. For sufficiently fine sampling, the first crossing occurs at k = ceil(2/θ_n) ≤ 19n. [PhaseTimer](LightDeflection/PhaseTimer.lean) bounds the rounding error in time by εh. [EntranceClock](LightDeflection/EntranceClock.lean) proves that the receiver clock √density(χ)/19 equals one throughout this interval. Thus the elapsed time obtained by summing the actual clock readings tends to 2/√24. The theorem measuredTransit recovers √12 from the first crossing and elapsed time.

Both stations begin inside the prepared field. This procedure times a phase pattern with a common phase reference. It does not send new information between the stations or construct the populated observer’s radar ruler.

## 3. Test the front beyond the cut

Before arrival the clock rate there is rad(s,i)/19 for small native source strength s, including χref/19 at s = 0. Turning off the source leaves the populated background in place. The incident clock cannot simply be extended across the cut.

[FrontThreshold](LightDeflection/FrontThreshold.lean) applies [spot and packetCone](LightDeflection/Tip.lean). At depth cut + 2m with the m-step backward ancestor in the patch, under the Bath hypotheses, the first possible reading on layer m+1 obeys

    (‖χ component 0‖ + ‖Ψ component 0‖) / |u| ≤ (1/20)^m.

For any fixed positive fraction of |u|, all sufficiently distant such stations must cross later if they cross at all. This bound is uniform in the preparation. A delay of even one update is compatible with the theorem. It gives no positive lower bound on the delay in continuum time, and no bound on the energy of the trailing pulse.

## 4. Test the forward-mode shortcut

Keep the symbols and rotating-frame angles from [Low Pulse](LOW_PULSE.md). Here k is spatial phase increment, y is the positive temporal angle of a forward root, and v = dy/dk measures diagonal depth per update. For L(k) = 32(1 − cos k) + 4(1 − cos 2k), put t = h²L(k). The ratio r is the signed Ψ amplitude with χ amplitude one. The constants A, B, M and the rotations α, β are those of the populated reference.

    r = −(a(y) − tA)/(tM)
    S = A − 2Mr + Br²
    J = Im(α exp(−iy)) + r² Im(β exp(−iy))

[ForwardRows](LightDeflection/ForwardRows.lean) bounds 1 ≤ S ≤ 2(1+r²) and −J > (1+r²)/4 for 0 < L ≤ 22 and 0 < y < π on the determinant. [ForwardSlope](LightDeflection/ForwardSlope.lean) differentiates the same coupled determinant used in [GroupVelocity](LightDeflection/GroupVelocity.lean) locally at each sampled pitch.

    (−2J)v = h²(32 sin k + 8 sin 2k) S
    |v| ≤ 4h² |32 sin k + 8 sin 2k| → 0  as k → 0⁺

The bound applies to either forward root wherever the local differentiability and dispersion hypotheses hold. The choice can change at each resolution. No smooth continuation through zero is required. The theorem convertedSlope preserves zero after division by the source-free χ clock and multiplication by any convergent finite unit factor.

At fixed k = π/3 the earlier positive speeds still apply. The wavelength then spans six depth increments and shrinks in Maxwell coordinates under refinement. Holding a nonzero coordinate wavelength fixed instead sends k to zero. The calculation rules out importing a positive speed by following one of these small-k branches with regular unit conversion. It does not prove that the interface preserves k or that a nonlinear packet stops.

## Decision for the comparison

The missing measurement is transmission in the source-free populated exterior. Use a receiver outside the initial support and track a reproducible arrival at fixed measured separation as the mesh refines. Determine from the coupled entrance dynamics whether appreciable signal reaches a propagating carrier with a resolved envelope, or whether the actual received response vanishes on that time scale. A prepared populated wave alone cannot supply this transfer. The same clock and ruler must then apply to matter and light. Neither K nor L nor their ratio has been derived here.
