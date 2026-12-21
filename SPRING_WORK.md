# Can the surrounding fields take back more than the χ spring delivers?

[Receiver definitions](PULSE_RULES.md) · [Phase matching](PHASE_MATCH.md)

For the record starting at launch, spring work minus the fields’ **net** withdrawal equals the remaining transverse kinetic energy. At either receiver this difference is always nonnegative. Over all layers from the receiver outward it is strictly positive at every finite stopping time from first contact onward. The proof of strictness uses the advancing edge. It does not establish that a fixed fraction of the pulse survives in the interior.

After first contact the fields can draw on energy already present. For every later stopping time, any excess of net withdrawal over spring work is at most (361/2) (1/20)^(2m). This tends to zero as the station index m grows. A vanishing possible loss is compatible with zero lasting signal.

## What is being measured

* **Discrete dynamics.** Use the same source-free populated v40.5 testShot 76 n. Every lattice site evolves complex χ and Ψ vectors with step 1/19. The [plane reduction](LightDeflection/DepthUpdate.lean) retains all 19 stencil points. Write C and P for the transverse components χ[0] and Ψ[0].
* **Receiver measurement.** The stations have depth z = 2m with m = n or 2n and n ≥ 2. A sample indexed by k reads layer k+1. The final sample is N = 76n. [SlabGuard](LightDeflection/SlabGuard.lean) relates those station readings to the finite launch. Exterior sums count one representative per depth in the plane solution through 2N+2. These discrete work and flow tests do not convert layer counts into internal clock time or ruler distance.
* **Continuum interpretation.** The estimates below hold at finite resolution or in the stated limit at pitch 1/n. They supply no measured signal speed, spacetime law or bending angle.

The spring and return scores in the [previous calculation](PHASE_MATCH.md) are signed correlations with neighboring motion. Treating the return score as energy absorbed by the fields would misidentify the observable. We compute work directly here.

## 1. Actual work at a site

Let L be the positive depth stencil. The center coefficient is 18, the two nearest depth layers each carry −8, and the next two each carry −1. The real pairing ⟨a,b⟩ takes the real part of conj(a)b. The direct spring acceleration is −2LC. Pair it with the centered displacement divided by two.

    pₖ = ⟨−L Cₖ₊₁, Cₖ₊₂ − Cₖ⟩
    Kₖ = (361/2) (|Cₖ₊₁ − Cₖ|² + |Pₖ₊₁ − Pₖ|²)
    Kₖ₊₁ − Kₖ = pₖ + jₖ

Here jₖ is the previously defined [joint work](LightDeflection/WakeWork.lean) of the on-site forces and the area coupling on these transverse components. Positive j supplies energy and negative j absorbs it. K measures transverse motion only. [PayLaw](LightDeflection/PayLaw.lean) uses tickWork, Carrier.kickSplit and combinedWork. This is the exact centered update.

Let W = Σ pₖ and T = −Σ jₖ over 0 ≤ k < N. Thus T is absorption **minus** supply. For any site of positive depth that starts at rest, [PayStation](LightDeflection/PayStation.lean) gives

    W − T = K_N ≥ 0.

Equality holds exactly when both transverse components are unchanged between layers N and N+1. Individual updates can have either sign in the work identity. The cumulative inequality does not guarantee a gain at each update or a positive W when the fields supply energy.

At first contact the spring really does positive work. [PayContact](LightDeflection/PayContact.lean) proves W > max(0,T) there. It also gives W ≥ (3/722) |leadC(m−1)|² from the earlier front alignment theorem. The direct sampled flow still sums to zero at this first instant by [CutArrival](LightDeflection/CutArrival.lean).

## 2. The entire exterior and the later pulse

Write Wₑ, Tₑ and Kₑ for the corresponding exterior sums. [PayExterior](LightDeflection/PayExterior.lean) proves for every N ≥ m

    Wₑ − Tₑ = Kₑ ≥ (361/2) |C(N+1, 2N)|² > 0.

In this display the layer index is N+1 and the depth is 2N. The nonzero contribution comes from the leading layer at that time. If A is gross absorption and S gross supply, Tₑ = A−S. Consequently Wₑ > A holds exactly when Kₑ > S. That stronger claim remains unproved for the entire record. It would be incorrect to count every withdrawal while silently discarding supply.

[PayTail](LightDeflection/PayTail.lean) and [PayWindow](LightDeflection/PayWindow.lean) remove the first arrival by summing updates m ≤ k < N. For the station this gives K_N − K_m. Only the receiver layer can be moving in the exterior at m, so the corresponding exterior difference is Kₑ(N) − K_m. The common initial amount satisfies

    K_m = (361/2) linePower(n,m,m) ≤ (361/2) (1/20)^(2m).

For every ε > 0, both later balances exceed −ε for all sufficiently large n and **all** N ≥ m simultaneously. This includes the full observation window. A pulse that first builds up and later returns almost all its energy is still consistent with this theorem.

## 3. S1 needs a signal that survives refinement

A final balance can hide large changes of opposite signs. [PayVariation](LightDeflection/PayVariation.lean) counts their magnitudes before adding. [PaySignal](LightDeflection/PaySignal.lean) proves

    V = (1/n) Σ_{m ≤ k < 76n} |pₖ + jₖ|
    V ≤ 1444 collectedAt(76,n,m).

The constant follows by bounding each absolute kinetic change by the two nonnegative kinetic energies, then using the adjacent-sample square identity in [PayReading](LightDeflection/PayReading.lean). The [first contribution vanishes](LightDeflection/LateWeight.lean). If V stays above a fixed b > 0, the normalized later intensity eventually exceeds every threshold below b/1444. If later intensity tends to zero, V must tend to zero too. Neither alternative has been proved for the specific evolving fields. The original sufficient count of c n kicks above a fixed size also remains open.

The phase-matched view gives an independent check. Let A and B be the reconstructed spring and return amplitudes from [MatchTrace](LightDeflection/MatchTrace.lean). Let X and Y be the sums of their squared magnitudes, Z the sum of their real pairings and U the sum of |P|² over samples m+1 through N. With R = radius0, [PayInterference](LightDeflection/PayInterference.lean) proves

    R² Σ linePower = X + Y + 2Z + R² U
                   ≥ (√X − √Y)² + R² U.

Large spring and return signals can erase the χ reading only to the extent that they overlap with opposite signs. These are squared signal amplitudes, distinct from p and j.

## 4. S2 needs forward passage

The spring acts on both sides of a station. [PaySplit](LightDeflection/PaySplit.lean) separates work by the shallower layers from work by the deeper layers. Define E as minus the work by the deeper layers. Let H be the previous exterior energy including the crossing links, F the net cut flow, and D the direct sampled flow. [PaySigns](LightDeflection/PaySigns.lean) gives

    F = Wₑ + (H − Kₑ)
    D = K_N + T + E − contactTerm(N).

Wₑ and Tₑ refer to the exterior. K_N, T and E in the second equation refer to the station. The final endpoint and the bypass link are retained. The original S2 test requires F and D both strictly positive at each station.

Six units of the 24 neighbor weights connect sites at the same depth. [PayLinks](LightDeflection/PayLinks.lean) keeps those positive terms, raising the kinetic coefficient in the energy bound from 337 to 343. It proves

    361 H ≥ 343 Kₑ
    361 F ≥ 343 Wₑ + 18 Tₑ.

Since D = F − O, where O is the signed bypass and endpoint correction, [PayMargin](LightDeflection/PayMargin.lean) gives a sufficient test

    343 Wₑ + 18 Tₑ > 361 max(0,O).

If net supply −Tₑ is at most 19 Wₑ, then F ≥ Wₑ/361. This is conditional and still requires the direct-flow check. A positive Kₑ alone cannot ensure that the spring supplied the energy or that the carrier traveled forward. No estimate here forces the sufficient inequality throughout refinement.

## Reuse and remaining question

This calculation extends the local matched-force work at [the same dependency pins](lake-manifest.json). It uses the existing C19 spring split, centered work identity, quiet cone, kinetic and link energies, and receiver tests. The Dark Matter matched return experiment has a different preparation. The uniform Dark Energy carrier and the Klein–Gordon vacuum have different spring hypotheses. No result from those histories was transferred to this one.

The open issue is whether the later record retains order-n total motion changes, or another positive intensity bound, **and** enough signed forward work after the actual endpoint correction. No simulation was used.
