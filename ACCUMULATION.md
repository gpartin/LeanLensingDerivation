# Stage 14h · Does the inward signal last?

**We can isolate exactly which changes in χ and Ψ can affect the final reading. The direction of the complete two-plane pulse is still open.** One part of the interaction records only how much is present at the start and end. A second part can cancel when the fields return to an earlier state. The work across the detector boundary matters too.

This uses the freely evolving [two-plane launch](PASSAGE.md) and the signed component-0 work from [Stage 14g](DEPARTURE.md). No simulated trajectories, imposed paths, fixed optical index or assumed mix of rays enter the calculation. “Inward” on the positive-offset side means negative lateral work with positive forward work. We measure accumulated transport. Individual updates can have different signs.

## 1. Start from the earlier balance

On the six sites, xᵢ = i₁ − i₂ − b is −1 toward the source and +1 away from it, with b the positive launch offset. These are stencil labels. Write qₙ for the entire field state on layer n. Sum N changes starting at layer 2. The [departure identity](LightDeflection/ExitBalance.lean) gives

    T(N+2) = F + 2 Z(N+2) − B(N) − 2 C(N)
    C(N)   = Σ_{n=2}^{N+1} Σᵢ xᵢ pump(qₙ,qₙ₊₁,i).

T is the cumulative sideways reading. Z measures the signed kinetic and local work still present, B is the accumulated signed work at the boundary, and C measures changes in the coupled field coefficients. F = T₂ − K₂ uses the first sideways reading T₂ and the initial kinetic moment K₂. For b ≥ 2 and sufficiently weak positive source under the [early-result hypotheses](WAKE.md), K₂ < 4 T₂ < 0. Hence F > 3 |T₂|. F is an accounting threshold. Its positive sign by itself gives no final direction.

## 2. Check the first change and the symmetry controls

Both measured components vanish on these sites at layer 2. Their local overlaps with layer 3 are therefore zero. Only the area coupling W = χ ∧ Ψ can contribute to C(1). Reversing the prepared carrier gives the same first change at each site. The rear launch cannot yet change the required products, even on the neighboring sites. This proves equality between orientations, leaving the common term in each individual reading.

[Delayed](LightDeflection/Delayed.lean) · [FirstChange](LightDeflection/FirstChange.lean) · [PairedChanges](LightDeflection/PairedChanges.lean)

For the original orientation, [changeBaseline](LightDeflection/PumpMirror.lean) gives C(N) = 0 at every N when the source strength is zero or when the launch is centered. Reflection exchanges sites with opposite xᵢ. Neither symmetry fixes the off-center, positive-source sign.

## 3. Remove changes that can only store energy temporarily

At a single site use c = |χ₀|² and p = |Ψ₀|². Here 0 selects a vector component. The vacuum scale is 19. The quantities c⊥ and p⊥ are sums of the squared magnitudes of components 1 and 2. A prime means the next layer and Δf = f′ − f. The multipliers in the field equations are

    R  = 3 (c + c⊥ − 361)⁵ / 19⁸
    Aχ = p + p⊥ + R
    AΨ = c + c⊥ + p + p⊥.

Substitute the identity Re(conj(a)b) = (|a|² + |b|² − |b−a|²)/2 into each overlap. Collecting the terms in c and p gives the exact [loadSplit](LightDeflection/LoadCancellation.lean)

    U = (2 p c + p²)/4
    pump = ΔU + H
    H = [(Δp⊥ + ΔR)(c+c′) + (Δc⊥ + Δp⊥)(p+p′)]/4
        − [ΔAχ |Δχ₀|² + ΔAΨ |ΔΨ₀|²]/4
        + areaPart.

The first line of H keeps the other components and the nonlinear χ response. The next line keeps the size of the complex field steps, including phase changes. The last term is the [area interaction](LightDeflection/Changing.lean) evaluated in both time orders and subtracted. No sign has been assigned to H. U is just the indicated quartic expression.

Write M(n) = Σᵢ xᵢ U(qₙ,i) and HΣ(N) for the same signed sum of H over the N changes. Each intermediate U occurs once with each sign. Thus

    C(N) = M(N+2) − M(2) + HΣ(N)
    M(2) = 0.

Even large fluctuations in U disappear from the final sum if the measured fields fade on these six sites. [loadElimination](LightDeflection/Reduced.lean) needs no decay rate. It leaves HΣ and B to be determined.

## 4. Check which oscillations can cancel

The field-change function reverses sign when its two states are interchanged. After the shared first change, group consecutive steps in their original order. Let X, Y and Z′ be the full states on layers 2k+3, 2k+4 and 2k+5. Then

    residual(k) = Σᵢ xᵢ [pump(X,Y,i) − pump(Z′,Y,i)]
    C(2N+1) = C(1) + Σ_{k=0}^{N−1} residual(k).

If the system comes back to X in two steps, this pair contributes zero to C. Boundary work remains separate. Subtracting the two launch orientations removes C(1) exactly. [Fading](LightDeflection/Fading.lean), [PairLimit](LightDeflection/PairLimit.lean) and [Accumulation](LightDeflection/Accumulation.lean) show why grouping does not lose intervening times under local clearance. The individual increments then tend to zero. The boundary and field changes can be grouped together even if their separate series fail to converge. Small increments alone do not guarantee a finite total.

## 5. Decide what an inward result would require

Define L(N) = B(N) + 2 HΣ(N). The exact finite-time formula is

    T(N+2) = F + 2 Z(N+2) − 2 M(N+2) − L(N).

At N = 0 this returns T₂. Under [local clearance](LightDeflection/Clearance.lean) the measured fields fade on the screen and its immediate neighbors with the specified force factors bounded. Both endpoint terms then vanish in the limit. Under this condition [reducedPassage](LightDeflection/Reduced.lean) proves T converges exactly when L does. For a positive finite forward total S and limit L∞, [netVerdict](LightDeflection/Reduced.lean) gives

    limiting sideways / forward = (F − L∞) / S
    inward exactly when L∞ > F.

Equality gives zero and a smaller value gives outward. A strict inward limit implies inward cumulative readings for every sufficiently late cutoff. [pairedDirection](LightDeflection/Accumulation.lean) also proves that persistence in the paired representation. None of these tests supplies the missing inequality for this pulse.

## 6. Account for every site within reach

At any finite horizon N, expand the launch patch by N rounds of its 18 neighbors to form D. [Stage 14g](LightDeflection/Entire.lean) excludes any missed component-0 work outside D. Apply the same cancellation on D from layer 0 to layer N. Let J(n) be the balance moment on D minus the signed U moment there. [allSitesTest](LightDeflection/AllSites.lean) proves on every aperture covering D

    T(N) < 0  ↔  J(N) − J(0) < Σ_{n=0}^{N−1} Σ_{i∈D} xᵢ H(qₙ,qₙ₊₁,i).

This has no unknown outer boundary term and requires no decay. D is fixed within each sum and changes with the horizon. Its endpoint value need not vanish as N grows. This spatial total also includes any returning work.

## 7. Test a shortcut against the original equations

Bounded fields confined to one site can still make C oscillate forever. Set χ identically zero and use only one real Ψ component on an outer detector site. W vanishes. The native recurrence becomes

    next = 2 y − x − y³/361
    t³ = 2,    a = √(361(1+t)),    d = −t a.

With x and y the preceding and current values, the sequence a, d, a repeats. Every measured bond current and lateral total is zero. Yet C(3N) = 0 and C(3N+2) = (d²−a²)ad/2 ≠ 0. [ReturnOrbit](LightDeflection/ReturnOrbit.lean), [ReturnSum](LightDeflection/ReturnSum.lean) and [noUniversalLimit](LightDeflection/NoLimit.lean) verify this directly. This control has no gravitational source, no incident carrier and no clearance. It rules out a general convergence argument based only on boundedness, spatial localization and zero current. It leaves our prepared pulse undecided.

[Stage 14i](SURVIVING_BOUNDS.md) gives two estimates for this problem and a minimum squared change for reversal, with a route to convergence that bypasses a separate clearance assumption.

## Remaining proof

Establish clearance or control the two endpoint terms directly on the actual two-plane solution. Bound the combined late boundary and H contributions against F and prove a positive finite forward total. For a physical outgoing angle, also separate returning radiation and account for other components and aperture coverage. The next useful estimate concerns the actual history.
