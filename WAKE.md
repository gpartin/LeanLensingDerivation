# Stage 14e · The first inward transfer behind the tip

**One update after a straight first arrival, the source-facing links carry more transverse work than their outward partners.** This is an early, local result in the C19 model. The net direction of the complete pulse is unresolved.

## What was compared

Imagine the first disturbance just reached a lattice site. At the next update one link goes straight ahead by two diagonal planes. Six others advance by one plane. They form three pairs. In each pair one link moves toward the source's side of the beam and the other moves away. The two members have the same stencil weight.

The two-step measurement compares these partners. It also collects **every** transverse contribution on the plane just behind the advancing tip. It uses the same current, moving interface and control as the [finite pulse calculation](PULSE.md). The result concerns signed work in component 0 of χ and Ψ, using the specified allocation of bond work.

| Quantity | Meaning |
| --- | --- |
| i = (i₀,i₁,i₂) | Integer coordinates of a lattice site |
| D(i) = i₁+i₂ | Diagonal plane number along the incident direction |
| b = j₁−j₂ | Signed offset of the leading launch site j from the source axis |
| c = D(j) | Plane where the vacuum preparation ends |
| s | Point-source strength. Zero still has a populated rotating background |
| a, e | Nonzero carrier amplitude and phase scale in the Maxwell preparation |
| G | Gravity's exact C19 point-source Green function |
| T, S | The control-subtracted sideways and forward readings |

The source sits at the origin. The proof uses b ≥ 2, so even the closer sampling sites avoid the pole. Negative T means transfer toward smaller lateral coordinate. The plane count and b label the stencil. They do not calibrate physical lengths.

### Preparation matters

A finite patch of the two Maxwell layers has **one leading site** j. Every other illuminated launch site has D ≤ c−2. The trailing shape is arbitrary subject to that gap. A single site is an allowed example. A flat, broad illuminated leading plane falls outside this result. The sharp cutoff can itself launch a disturbance. After initialization the full nonlinear equations advance both fields freely.

1. On layers 0 and 1 the input occupies the vacuum side of the cut.
2. On layer 2 the site m = j+(0,1,1) at D=c+2 receives strictly positive forward work and zero sideways work. A unique edge can reach it.
3. On layer 3 the fastest possible signal is at D=c+4. The six receiving sites at D=c+3 form the plane sampled immediately behind it. This is their first possible arrival. It is the next update at m.

This distinguishes the evolution of the first reached site from a late-time measurement at a distant detector. The straight first arrival follows from the chosen lattice geometry and gate. We make no priority claim or general prediction about the earliest observed photons.

## Why the nearer side wins

[GreenOrder](LightDeflection/GreenOrder.lean) compares a point i on the source side of the beam with its reflection across the beam centerline. The exact reflection is M(i) = (i₀,i₂+b,i₁−b). For b>0 and i₁−i₂<b the proof gives

    G(i) > G(M(i)).

The difference tends to zero at infinity. A negative minimum would have to propagate across neighbors to the source, contradicting its positive load. A zero interior minimum is also impossible. A diagonal edge that jumps over the reflection plane lands on the site's own mirror. That special case is included. No radial continuum approximation is used.

[Routes](LightDeflection/Routes.lean), [Head](LightDeflection/Head.lean) and [Plane](LightDeflection/Plane.lean) count all paths. Let d be a stencil offset gaining one plane. A receiving site i = m+d can be reached in two updates in precisely two ways.

    j → m → i
    j → h → i,   where h = j+d

The routes meet at i. Their amplitudes must be combined before work is assigned to a link. [Coherence](LightDeflection/Coherence.lean) retains the complex phases. At zero strength the relevant matter amplitudes agree, so their squared difference has zero first derivative. This is why a derivative of their real overlap can be calculated from the two population derivatives without assuming locked phases at nonzero strength.

## The measured sign

Write w(d)=2 for a face and 1 for an edge. With A₀=(2/361)²a²/361, the work sent from m along d is A₀ w(d)² times a two-path expression H. Let p, r be the axial Ψ and χ components at i on layer 2, and u, v the axial Ψ components at m and h. The brackets mean the real part of one complex amplitude times the conjugate of the other.

    H = 2 + (3⟨p,u⟩ + ⟨p,v⟩)/361
          + (|p|²+|r|²)(|u|²+⟨u,v⟩)/361².

[Fan](LightDeflection/Fan.lean) derives this from the actual two-layer update. [WorkOrder](LightDeflection/WorkOrder.lean) differentiates with respect to s at zero. For an outward link and its inward partner the term at m cancels. The remaining difference is

    H′out − H′in = Cᵢ [G(i_out) − G(i_in)] + Cₕ [G(h_out) − G(h_in)].

Both coefficients are strictly positive. In the notation below r₀=15.130466 is the ambient χ radius, ρ₀ is Gravity's reference matter population and L is the derivative of the radial force per amplitude with respect to squared radius at that reference.

    Cᵢ = 4r₀ [361L + ρ₀(L−1)] / 361² ≈ 0.02380533
    Cₕ = r₀ L [361 + ρ₀ + r₀²] / 361² ≈ 0.02035493

Both Green differences are negative. Each pair therefore transfers more work on the inward link at sufficiently small positive strength. The statement covers a neighborhood of zero and gives no numerical upper limit on strength.

[Screen](LightDeflection/Screen.lean) includes the alternative path into each receiver. Its last link has no sideways projection. [Six](LightDeflection/Six.lean) proves that the source-off forward total is 36 A₀ H₀ > 0, where H₀ is H at zero strength. Define R as the sum over the three outward directions of w(d)² times the paired derivative difference above. Then

    T(0) = 0,     T′(0) = A₀ R < 0,     (T/S)′(0) = R/(36 H₀) < 0.

[Turn](LightDeflection/Turn.lean) proves T < 0 and S > 0 for sufficiently small s > 0. [Downstream](LightDeflection/Downstream.lean) checks the signs again at m using the three pairs plus the seventh straight link. Its forward projection includes that link. Its sideways projection agrees exactly with the six-site screen. The screen and the outgoing links are two views of the same transfer.

## What the control rules out

The theorem `staticControl` repeats the measurement at e=0. The incoming carrier is then identical on both initial layers. The spatial patch and discontinuity still evolve once released. **Both early readings are unchanged.** A moving phase is unnecessary for this effect. The calculation establishes source-biased spreading of this prepared disturbance. It cannot isolate light-specific propagation, identify a far-field ray, or supply a lensing angle in physical units.

## What could reverse the answer?

For launch and detector patches symmetric about the beam, [Margin](LightDeflection/Margin.lean) reuses the Stage 14 long-window criterion. The early inward margin is −A₀R > 0. If the absolute estimates required by `Tail` hold and the total source-off forward work is positive, the full weak-source ratio turns inward exactly when the sum of all later signed lateral derivatives is less than this margin. The theorem also bounds that later sum by the remaining error budget.

[Stage 14f](PASSAGE.md) also fixes an inward part of the next reading and tracks the remaining terms exactly. A one-plane launch loses incident direction information for all time. The two-plane control retains that information and still shares the early sign under reversal.

The late-time estimates are open. Later arrivals can depend on the phase, the rest of the beam, the interface and the detector aperture. This is a short-window result for component 0. The entire outgoing radiation field and its eventual direction still need a transport proof.

## Reproduction

Run `python verify.py`, `python check_pins.py` and `python check_wake.py`. The independent check enumerates stencil offsets and differentiates the two-component work by exact rational arithmetic. It does not evolve any fields. All Lean declarations here are in `LightDeflection.Dynamic`.
