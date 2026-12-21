# What cancels between two neighboring sites?

[Lean proof](LightDeflection/BondCancellation.lean) · v40.5 / V3.7

**The shared local restoring force cancels in an antisymmetric combination of the two wave equations. The measured difference L − 4K remains open.** A local cancellation does not require a common light and matter response.

## From the native update to the receiver

At source strength s, let u and v be component zero of complex χ at the two ends i and j of a directed bond. The dot means Re(x conj(y)). Define a signed quantity that compares the two ways of crossing between adjacent time layers.

    Jₙ = uₙ₊₁ · vₙ − uₙ · vₙ₊₁
    Vᵢ = |Ψᵢ|² + 3(|χᵢ|² − 361)⁵ / 19⁸

Write Pᵢ for the neighbor part of the χ spring plus the full χ–Ψ area force, as defined by `spatial`. At layer n+1 the native update gives

    Jₙ₊₁ − Jₙ = Tₙ
    Tₙ = (1/19)² [(Vⱼ − Vᵢ)(u · v) + Pᵢ · v − u · Pⱼ].

The equal part of V and the self term of the direct spring disappear. Site differences and the spatial coupling survive. This holds before differentiating, at every source strength. Removing a common term from this equation does not remove its effect on the evolved fields.

Let Sₙ be one quarter of the difference between the two sites' squared signal amplitudes, summed over layers n and n+1, in the order j minus i. By `one`, the signed flux in update n is Sₙ₊₁ − Sₙ + (Jₙ + Jₙ₊₁)/2. The exact change relative to the same launch at zero source, divided by the bond weight, is therefore

    ΔS_N + N ΔJ_N − Σ[k < N] (k + 1/2) ΔTₖ.

Both initial layers cancel because the launch is fixed. This is `record` combined with `terminal`. The formula includes returns and makes no assumption about escape. The last sum weights the same force contrast differently depending on when it occurred. Opposite forces at different times can have zero total and a nonzero time-weighted sum.

## Which terms can be dropped?

* `dark` and `nonzeroBoundary` test the actual tandem launch. At the plane five depth units beyond j with cutoff 2 and positive lateral label, the force sum on the crossing bonds is zero because the outer endpoint stays dark. The transverse moment derivative is strictly negative. The endpoint alone can produce a signal at this cut. This is one plane, not the outgoing angle.
* `finalZero` and `clearedReceiver` show that when the zero-source control vanishes at both ends of each crossing bond on the final two layers, the derivative of the entire endpoint term is zero. Its source derivative need not vanish. This is a sufficient condition. Exact clearance is unproved for the physical pulse. Small final amplitudes alone give no uniform estimate because J_N is multiplied by N.

## The coefficient

`identity` applies the actual four receiver normalizations and measured scales. It uses [fullCalibration](MATCHED_RESPONSE.md) for the independent unpushed matter response A, retaining its phase, amplitude and node contributions. With X the impact-weighted light response and the local background shifts in the same units,

    L − 4K = (X − A)/√2 + δL − 4δK.

When all four controls clear, `clearedGap` replaces X with the four-plane projection of the negative source derivative of the first time moment of T, retaining every control energy denominator. For the general case `timeMoment` retains the final pair. Radiation and expansion corrections are symbolic inputs.

The proof does not establish that this projected force history and the independent matter measurement agree or stay separated in the ordered limits. Both require a positive post-transient matter calibration and a genuine escaping-light measurement. No simulation, fitted coefficient, exchanged limit was used.
