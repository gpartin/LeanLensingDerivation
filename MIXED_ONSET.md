# Which way does the mixed wave first respond?

[Metric wave transfer](METRIC_TRANSFER.md) · [Lean](LightDeflection/MixedOnset.lean) · [External interval checker](check_mixed_onset.py)

**The initial response of the signed excess-charge center is outward in the chosen lattice coordinate.** The side nearer the source feels a larger change in the local restoring coefficient, but that coefficient alone does not give a force on the whole wave. Both fields change phase and exchange charge with neighboring sites. The direction follows from adding all the signed transfers.

This is the first source-sensitive charge-center acceleration after preparing one finite copy of the traveling wave in the populated background. The result compares that launch with its source-free control. It does not establish sustained repulsion, the path of the intensity peak, a measured acceleration in physical units or a value of the deflection coefficient.

## Which launch?

Take local coordinates (x,y,z) and place them at (x,B+y,−B+z) with integer B ≥ 7. The source is at the origin. The archived wave travels along the first axis. Increasing u = (site₂ − site₁)/2 is inward, with component indices starting at zero. The finite patch contains x from −4 through 4 and y,z from −1 through 1.

Use the archived pair of layers with time labels t and t+1, for each t from −26 through 26. Remove a common matter phase, so the transverse matter components are 19 U(t) and 19 a U(t+1). The axial regulator components are 19 R(t) and 19 R(t+1). Here a, U and R come from the [archived root certificate](MOTION_REUSE.md). Keep the point history’s axial matter on every site. Outside the patch keep the whole point history. There is no periodic wrap at the edges of this patch.

These are 53 different start phases of the incoming solution. They are not a trajectory through 53 updates in the new environment. This diagnostic leaves the two-site probe unchanged. Only the separate periodic wave is already known to translate indefinitely.

## Charge and current

For each launch the total excess Q is positive and independent of the source strength s. The first current is independent of s as well. The first possible change in acceleration therefore comes from W = χ × Ψ on layer 2. In the occupied plane its only nonzero component is

    W₁ = χ₀ Ψ₂ − χ₂ Ψ₀.

The subscripts here are component indices. The first product includes the newly generated transverse regulator. Dropping it would omit a response to the background. The theorem `component` obtains both products from the full native advance. The outer shell is needed because the wave can activate a neighbor beyond the 81 initial sites. Sites beyond that shell have zero W at this layer.

For each directed link i to j let w be 2 for a face neighbor and 1 for an edge neighbor. The theorem `projected` and the signed continuity law give

    F(s) = −Σ (uⱼ − uᵢ) w Im[conj(W₁ᵢ) W₁ⱼ] / 361
    a(s) − a(0) = 19 [F(s) − F(0)] / Q.

The sum includes both orientations, every active site and every crossing of the original boundary. The derivative is taken at zero on this fixed launch. Theorems `positionStart` and `positionOne` give identical starting centers for the two readings. With a strictly negative coefficient, `positionTwo` puts the next charge center farther out than in the source-free control for sufficiently small positive s. The same field appears in both factors of every product.

## How the sign is checked

Each field derivative is linear in the values of the point kernel G. The calculation uses the local variable s G(i) separately at each site. Off the source the regulator radius has slope −1 in this variable. The matter density has slope 2 χref times the derivative of the restoring well. The real and imaginary parts of the matter phase step both change. The full position and phase dependence is included in the integer interval calculation.

Reflection about the beam swaps y and z. It leaves the launch invariant and reverses u. Hence mirrored coefficients are exact negatives. In local coordinates write d(i) = G(i) − G(mirror i) on y < z. The previously proved `greenOrder` gives d(i) > 0. The response is a sum of signed coefficients times these positive differences. At t = 0 there are 31 positive and 230 negative coefficients before using the field equation. Counting signs does not decide the sum.

Off the pole, `greenEquation` gives 24 d(i) = Σ w d(j). A neighbor on the mirror has d = 0. A neighbor strictly across it can only be the reflected site, with d = −d(i). The checker redistributes negative upper bounds using this equation, then verifies the resulting certificate by recomputing the full weighted rows. All final upper bounds are nonpositive and at least one is strictly negative for every start tested. Every site used lies within six transverse labels of the center, so B ≥ 7 keeps the source outside. No approximation of G or replacement by a constant gradient is required.

## Verification boundary

Lean checks the reduction of the full charge-center acceleration, the component formula, differentiability, the harmonic sign implication and the weak positive-source conclusion given the finite coefficient estimate. That estimate and the archived root enclosure use external computer-assisted proofs. There is no claim that Lean independently verifies the integer arrays.

For the certificate interface, use b = 2B, c equal to the final integer upper bounds divided by 10³², and t equal to −6 times the accumulated redistribution multipliers divided by 10³². The factor 6 converts the raw weight to the normalized point operator. Each change to an upper bound adds a multiple of the zero harmonic row. The signed sum is therefore bounded above by the expression used in `verdict`.

The checker rounds outward on a 10⁻³² grid and starts from the archived 10⁻²⁰ coordinate enclosure. It checks the current twice, once from the directed links after phase simplification and once from the unsimplified four field components and the sitewise charge balance. The second calculation checks for discrepancies in every coefficient. It also replays the original root, transport and charge checks. No time-stepping simulation or fitted field was used.

Run `python -B -S check_mixed_onset.py <Metric-research-checkout>` with the original inverse as in [Metric transfer](METRIC_TRANSFER.md). Run `python -X utf8 verify.py --old`, `python -X utf8 check_pins.py` for the Lean environment. The sign belongs only to this preparation and initial reading. A later reversal remains possible.

The incremental audit covered 579 modules including 17 new theorems. The source and pin checks passed. The external checker rejected both a deleted harmonic witness and a reversed response at offset zero.
