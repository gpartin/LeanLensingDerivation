# Stage 14z · Separating sideways motion from uneven energy exchange

**A beam's measured center can shift because energy moves sideways, because the surrounding fields take or return different amounts on its two sides, or both.** The native equations separate these effects exactly between the two planes. We also derived an upper bound on how much sideways transport can still occur. Its value for the actual launch remains open.

This continues [Stage 14y](BEAM_IMPULSE.md) using the Paper 45 v40.5 / FlatV37 native update, the two-site launch and the [Stage 14v transverse χ energy](CARRIER_PASSAGE.md). All results here are analytic. The two-plane result concerns this channel at finite distances. The sign for distant escaping light remains unresolved.

## 1. Count changes on a link

At the downstream end of a bond take three successive values u,v,w of transverse χ component 0. At the neighboring end take a,b,c. The original current before the positive C19 bond weight is exactly

    F = ( |b−u|² − |a−v|² + |c−v|² − |b−w|² ) / 4
    E₀ = ( |b−u|² + |a−v|² ) / 4
    E₁ = ( |c−v|² + |b−w|² ) / 4
    |F| ≤ E₀ + E₁.

These are the two successive link energies already present in the update. Adding the same complex constant to all six samples leaves the current and link energies unchanged. A static common value contributes zero here. The previous absolute field cost can be positive in that case. This is an algebraic test of the bound, not a proposed background solution or a claim that the new bound is smaller in every case.

[LinkSquares](LightDeflection/LinkSquares.lean) proves these identities and a bound for a four-sample temporal window.

## 2. Reduce the calculation to four depth layers

A C19 neighbor differs in depth by at most two. A bond crossing plane 2 has its downstream endpoint at depth 2 or 3. For plane 4 it is at 4 or 5. Define Aᵢ as the signed lateral coordinate relative to the launch axis, and eₙ(i) as the nonnegative native transverse carrier energy at site i, including the kinetic term and every incident link.

    Bₙ = Σ_{2 ≤ depth(i) < 6} (1 + |Aᵢ|) eₙ(i).

The factor covers both an unweighted crossing and the midpoint lever arm used for the lateral moment. The causal support grows with the cutoff. The proof includes the entire active aperture, with no assumption of a fixed beam width.

For either plane, let R be the accumulated signed transverse current P or its first lateral moment M. The following bound holds for the raw launch at every step and source strength.

    |Rₙ₊₁ − Rₙ| ≤ Bₙ + Bₙ₊₁.

The proof also covers any four-sample window with complex coefficients L₀ through L₃. Replace Bₙ in this inequality by 4 Σₖ |Lₖ|² Bₙ₊ₖ. This estimate retains the samples beyond the nominal cutoff and may be conservative. It does not assume that the four-frequency selector isolates every frequency of the actual pulse. See [DetectorBand](LightDeflection/DetectorBand.lean) and [BandWindow](LightDeflection/BandWindow.lean).

## 3. What the native dynamics must supply

Use Jₙ(i,d) for the signed current entering site i from direction d and Wₙ(i) for the work on this polarization by the other terms in the governing equation. The existing local energy balance gives

    rₙ = Bₙ − Bₙ₊₁
       = Σᵢ (1 + |Aᵢ|) [−Σ_d Jₙ(i,d) − Wₙ(i)].

The sum is over the same four layers. With the lateral weight, internal sideways transfers matter too. Release r can have either sign. In particular, energy returning to the band or supplied by the medium has to be counted.

Starting at cutoff N, for every later length m the exact identity is

    Σ_{k<m} (2k+1) r_{N+k}
      = Σ_{k<m} (B_{N+k} + B_{N+k+1}) − 2m B_{N+m}.

If B tends to zero and the signed sum on the left stays below a common C for every m, the sum of the nonnegative terms on the right before the subtraction also stays below C. This uses the existing [record-low proof](LightDeflection/DirectLimit.lean), so it does not assume m B_{N+m} tends to zero. Under clearance the two caps are equivalent. Clearance by itself is insufficient.

[BandRelease](LightDeflection/BandRelease.lean) and [BandSign](LightDeflection/BandSign.lean) show how the same C bounds the total variation of **all four raw readings** after N, including every intermediate cutoff and the limiting values. A filtered reading has bound 4 C Σₖ |Lₖ|². With the appropriate bound in place of the separate tail costs, the separation test from Stage 14y proves persistence and a strictly inward limiting slope if the margins hold. No independent convergence assumption on the four readings is needed.

## 4. What actually moves the center?

Take the upstream preparation at depth −2. Consider only the slab between the two planes, at depths 2 and 3. For any reference coordinate z and a fixed cutoff N define

* S as the lateral moment of transverse energy still in the slab, about z.
* D as the cumulative inward component of the transverse energy current in the slab. Positive means toward smaller lateral coordinate for the positive-impact launch.
* X as minus the cumulative lateral moment of the work on transverse χ in the slab, about z.

The [slab balance](LightDeflection/SlabSteering.lean) gives the exact finite identity

    (M₂ − z P₂) − (M₄ − z P₄) = S + D + X
    |S| ≤ (1 + |z|) B_N.

There is no initial energy correction for this preparation because the slab starts outside the launch support. A positive X can arise if the outer side loses more energy to other components. Such a shift of the center need not reflect a positive D.

Under the clearance and release conditions above, [TransportSplit](LightDeflection/TransportSplit.lean) proves separate convergence of D and X for z equal to the final near-plane center, assuming positive final P₂ and P₄. Write θ for the limiting change of center divided by the plane spacing of two. Then

    D∞ + X∞ = −2 P₄∞ θ.

The two-plane reading is inward exactly when D∞ + X∞ is positive. The stronger question of inward energy transport can be tested independently. The same unfiltered C bounds all remaining changes in D. If D at N exceeds C, D stays strictly positive at every later cutoff and in the limit. This last implication needs no sign assumption on X.

## What remains to be proved

1. Establish clearance and an upper bound on the time-weighted release for the actual launch. An alternative signed estimate could work if the absolute exposure is too large.
2. Compare that bound with the actual inward current and the detector margins. Determine how much of the measured movement comes from exchange. No such inequalities for the nonlinear launch have been assumed as findings.
3. Keep the remote limit and all-channel interpretation separate. The finite slab identity is for the raw carrier. The filtered bound alone does not transfer the slab decomposition or decide the sign.

See [V2 status](V2.md) for verification and the scope of the outgoing-direction goal.
