# Accumulated response of light and matter

19 December 2026 · [Lean source](LightDeflection/Accumulated.lean)

**Verdict.** The finite comparison can be made without resolving each internal electron oscillation. The sign and size of the limiting comparison remain open. Everything below concerns the first derivative at zero source on the existing two launches. No trajectory or fitted scale was supplied.

## What survives on the light side

Fix a crossing bond from i to j. Write x and y for its two transverse χ amplitudes on the zero-source run. F is the half-difference between the weak kick responses at a site and its reflected partner. The kick response is the derivative of the full coupled force increment, including the time step squared. It still depends on both χ and Ψ. [OpticalReflection](LightDeflection/OpticalReflection.lean) supplies the exact twice-summed displacement and the reflection cancellation.

For N recorded updates and 0 ≤ k < N, set

    S(m) = y(m) + y(m+1)
    T = x(N) + y(N) + x(N+1) + y(N+1)
    W(x,y,k) = S(k+1) − x(N+1) − y(N+1)
               + Σ[m=k+1,…,N−1] (S(m) + S(m+1) − T).

Discrete summation by parts moves the two time sums off the perturbed field. The boundary differences telescope exactly, retaining the last two control layers. The response of the bond in the reflection-reduced reading is

    (bond weight / 2) Σ[k=0,…,N−1]
        (⟨W(x,y,k), F(k,i)⟩ − ⟨W(y,x,k), F(k,j)⟩).

The brackets are the real inner product of complex amplitudes. See `byParts`, `integrated` and `transpose`. The last weight is y(N) − x(N+1). Two opposite kicks z and −z on one end at adjacent times contribute ⟨2 S(k+1) − T, z⟩ before the bond factor. Equal size alone does not cancel them. Timing matters because the control wave changes between the kicks.

Sum with the signed transverse offset over each screen and divide by its own net control flux. Difference the planes in each span and divide by their separation. Let H be the incoming slope response minus the outgoing one, times the native impact parameter. Theorems `measure` and `lightLaw` identify these with the original readings.

## What survives on the matter side

Reuse [ChargeReversal.aligned](LightDeflection/ChargeReversal.lean) on the full mixed probe. Let m be the post-transient start, D the positive duration, u = m+1 and v = u+D. Write J for the derivative of the charge current in the original inward chart. The factor 38 below includes the conversion to the full chart (2 × 19). The existing split is J(t) = E(t) + t A(t), where A is the shear from spatial differences of the background rotation rate and E retains the remaining response. Uniform rotation drops out. With initial charge Q, baseline R, measured leg time Tₗ and rate ρ, define

    P = (38 R² (Tₗ/ρ)² / Q) (J(v) − J(u)) / D
      = (38 R² (Tₗ/ρ)² / Q)
        [A(v) + (E(v) − E(u) + u (A(v) − A(u))) / D].

Only endpoints enter. Neither the change of shear during the window nor the remaining current was set to zero. A charge displacement can still include redistribution. The endpoint formula alone cannot certify transport of a localized core.

## Decision and exclusion

For aligned records with the stated matter launch, d is the common native length. Lean proves optical = d H and material = d P / 4. For any candidate c and source conversion g the difference is g d (H − c P / 4). Under the native conversion g d = 1/√2. The factor four here comes from the ruler convention. The dynamics still have to supply the match.

If P tends to a finite positive p, the converted matter response tends to p/(4√2). Then the ratio tends to four exactly when H − P tends to zero (`calibrated`, `decision`). These are tests on the readings.

`ceiling` bounds H² by U V. U sums squared control weights and V sums squared odd kick responses, each with the absolute geometric and normalization factors of the actual four cuts. This uses Cauchy–Schwarz before summing the oriented links. If U V ≤ P² − ε for a fixed ε > 0 arbitrarily far along the same family, `excludes` rules out convergence to four. A larger ceiling cannot prove a match, since it loses the sign and phase.

No existing estimate used here establishes this shortfall or the required signed equality on the physical family. The remaining issue is to control the scaled endpoints and the signed force projection over the same admissible limits, including core transport, surviving forward signal and common calibration. A finite mismatch, a first kick or an arbitrary force sequence cannot settle the physical coefficient.
