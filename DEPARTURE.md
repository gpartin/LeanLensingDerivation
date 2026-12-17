# Stage 14g · What cancels when the pulse leaves?

**The inward signal and the final direction are different questions.** The source-facing side of the six-site detector initially stores more transverse kinetic energy. Even links that point straight ahead contribute to this difference. If the detector clears, the temporary storage term cancels. The final direction of the actual pulse remains open.

We use the [two-plane release and its reversal](PASSAGE.md). Both start from the same gravitational preparation. The field equations advance without an imposed ray or a prescribed trajectory. The underlying control with an empty launch contributes zero in component 0. The equations below concern that component of the original signed bond work.

## 1. Separate where energy arrives from the direction it travels

Let j be the leading launch site and b = j₁−j₂ its offset from the axis. The second site lies at j+(0,−1,−1). The detector has three sites on either side of the incident path. Write xᵢ = i₁−i₂−b for position relative to that path. On the detector the source-facing sites have xᵢ = −1 and the outer sites have xᵢ = +1. These are stencil coordinates.

For each receiving site i there are exactly two paths in the [first window](WAKE.md). Call the work on the slanted last bond Aᵢ and that on the straight last bond Bᵢ. Only Aᵢ has a lateral projection. Reusing the kinetic balance for a previously quiet site gives

    early lateral reading T₂ = Σ xᵢ Aᵢ
    transverse kinetic energy at i = 2 (Aᵢ + Bᵢ)
    kinetic moment K₂ = 2 Σ xᵢ (Aᵢ + Bᵢ).

The kinetic moment is the outer-side kinetic energy minus the source-side kinetic energy. It measures where the work has accumulated. The detector reading measures the direction of transfer.

[StraightPartner](LightDeflection/StraightPartner.lean) compares the two routes using the original coupled work derivative. The intermediate at the tip is m and the alternate intermediate is h. Removing a common positive weight and launch factor, the derivative of Bᵢ−Aᵢ at zero strength equals

    2 Cₕ [G(h) − G(m)].

Cₕ is the positive alternate-path coefficient from Stage 14e. G is Gravity's exact lattice kernel. The m term cancels between reflected sites. G(h) is strictly larger on the inward partner. Thus for b ≥ 2 and sufficiently weak positive source strength the straight links have the larger inward **difference in loading**, although each straight link still has zero sideways projection. [Stored](LightDeflection/Stored.lean) and [TwoRelease](LightDeflection/TwoRelease.lean) give

    K₂ < 4 T₂ < 0.

The two initial orientations have the same K₂ and T₂. This inequality compares signed quantities in the chosen stencil normalization. It gives neither an angle nor a factor of four in the physical bending.

## 2. Cancel internal transfers

For any fixed finite set D, [Moment](LightDeflection/Moment.lean) multiplies the existing kinetic work balance at each site by xᵢ and sums over D. The link from l to i contributes (xᵢ−xₗ) Jᵢₗ to the lateral reading. Here Jᵢₗ is the signed incoming work from l. When summed from both endpoints, the midpoint terms (xᵢ+xₗ) Jᵢₗ cancel on every internal bond by antisymmetry. Only links crossing the boundary remain in that part of the balance.

[Polar](LightDeflection/Polar.lean) then uses the same field forces as the discrete two-layer update. Write Pᵢ(X,Y) for the local work formula using the forces at state X dotted into the component values in state Y. This includes the original symmetric sharing of link work. Linearity in Y gives

    local work at n = Pᵢ(qₙ₊₁,qₙ₊₂) − Pᵢ(qₙ₊₁,qₙ).

The notation qₙ means the entire coupled state at time layer n. Define

    Z(n) = Σᵢ xᵢ [kinetic energy at n − Pᵢ(qₙ,qₙ₊₁)]
    Dᵢ(n) = Pᵢ(qₙ,qₙ₊₁) − Pᵢ(qₙ₊₁,qₙ)
    X(n) = Σ_crossing (xᵢ+xₗ) Jᵢₗ(n) + 2 Σᵢ xᵢ Dᵢ(n).

Z is a signed endpoint term. It need not be positive and does not replace the native energy. X is a weighted combination of boundary and local work, not a second detector. With T(N) the original sideways reading over N updates, the exact identity is

    T(N) + Σ_{n=0}^{N−1} X(n) = 2 [Z(N) − Z(0)].

It holds at every finite time without a decay hypothesis.

## 3. Identify what can accumulate in the interior

The direct χ neighbor spring makes a symmetric contribution to Pᵢ. It drops out of Dᵢ exactly. It still moves energy between sites and affects the solution. [Changing](LightDeflection/Changing.lean) also cancels the symmetric area overlaps. What survives is expressed through changes between layers.

* The χ load is |Ψ|² + 3(|χ|²−361)⁵/19⁸. The Ψ load is |χ|² + |Ψ|². Each change in load multiplies the real overlap of its measured component on the two layers, divided by two.
* The area W = χ ∧ Ψ contributes changes in the other field components. For X at n and Y at n+1, the change factor for each k = 1,2 is

      χ₀(Y) [Ψₖ(X)−Ψₖ(Y)] − [χₖ(X)−χₖ(Y)] Ψ₀(Y).

  Here the subscript 0 denotes the measured vector component. It has no connection to the vacuum scale 19. Pair this factor with the corresponding W component on the other site in X, divide by 361, include both directions and the self subtraction with the C19 weights, then subtract the layer-swapped expression. The precise ordering is in `driftChanges`.

No fixed-background or slowly varying approximation enters. A rotating axial field can still contribute even if its magnitude is constant.

[Entire](LightDeflection/Entire.lean) and [ExitBalance](LightDeflection/ExitBalance.lean) give a separate check. At any finite horizon N take D to contain the launch patch expanded N times by the 18 neighbors. Every component-0 current outside it and across its outer boundary is zero throughout the observation. The accumulated reading then depends only on endpoint and coefficient-change terms. This checks coverage of the full spatial disturbance at finite times. It is a different measurement from the fixed six-site detector. Letting D grow with N does not prove decay at a fixed site.

## 4. Follow the pulse out of the detector

For the six sites the first arrival satisfies 2 Z(2) = K₂. This follows from their two previous quiet layers. [Transient](LightDeflection/Transient.lean) therefore gives the exact remaining work formula

    F = T₂ − K₂ > 3 |T₂| > 0
    L(N) = Σ_{n=2}^{N+1} X(n)
    T(N+2) = F + 2 Z(N+2) − L(N).

At N=0 the right side is exactly T₂. The positive number F is a threshold in this particular work identity. It is not an outward ray, a new force, or a requirement that three times the pulse energy return. The earlier Stage 14f threshold uses a different split of the same T.

[Clearance](LightDeflection/Clearance.lean) proves Z tends to zero if the measured χ and Ψ components fade on the screen and its immediate neighbors and the corresponding local and neighbor force factors remain bounded there. This step needs no assumed decay rate. The hypotheses are local. They have not been established for the actual released histories.

[Departure](LightDeflection/Departure.lean) proves that under those clearance conditions T converges exactly when L does, with T(∞) = F − L(∞). For a positive finite forward total the result is

| Late weighted sum | Direction recorded by the screen |
| --- | --- |
| L(∞) > F | Inward |
| L(∞) = F | Zero lateral total |
| L(∞) < F | Outward |

The cancellation also works between preparations. The two releases have exactly the same F. If both clear and have finite lateral totals, their difference is the reversed launch's L minus the original launch's L in the limit. No separate absolute summability of the two boundary and coefficient terms is required. A reversal-even response can still be caused by the source.

[Stage 14h](ACCUMULATION.md) removes a further endpoint term, pairs successive changes and derives the finite-time test across the full reachable region.

## What is left

The open mathematical task is to bound or evaluate the actual late weighted sum and the forward total and establish local clearance, or to exhibit persistent motion that precludes this interpretation. The exact equations give the decomposition. They have not supplied a sign or a convergent late sum for the two-plane history. A physical lensing angle would also require control of aperture losses, the other components and the far-field measurement.

Run `python verify.py` and `python check_pins.py` in the project root. No simulation was used.
