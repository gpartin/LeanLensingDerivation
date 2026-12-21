# Stage 14y · What do the two sides of the pulse feel?

**The first imbalance can cancel completely while the crossing energy still remembers when it occurred.** The exact reading involves the phase of the wave as each force acts. We reduced the entire passage to a test involving the two detector centers and the energy still to arrive. The sign for the actual launch remains open.

This is an analytic continuation of [Stage 14x](FORWARD_PAIR.md) in the v40.5 / FlatV37 native dynamics. It uses the previous two-site launch, C19 stencil, populated gravity history and transverse χ current. No simulated trajectories or new force laws enter the proof.

## 1. Subtract the force on one side from its mirror

Reflect each lattice site i about the lateral coordinate of the launch site j. Write m for the reflected site. For the transverse χ component f define the shared field E = (fᵢ + fₘ)/2 and the difference O = (fᵢ − fₘ)/2. The factor of two keeps f = E + O. The full difference is 2O.

At time n+1 define the local restoring coefficient R and the directed area term A using the same on-site density, exterior product and adjoint as the native update. The subscript 0 selects the first transverse component.

    R = −[ |Ψ|² + 3 (|χ|² − 361)⁵ / 19⁸ ]
    A = (2/361) adj(Ψ, lap(χ ∧ Ψ))₀
    D O(i) = Σ_d w_d [O(i+d) − O(i)]

Here D is the neighbor-minus-center spring sum. The native lap inside A uses the opposite subtraction order. The timestep is h = 1/19. Let G be the half-difference of the two acceleration increments, including h². [BeamImpulse](LightDeflection/BeamImpulse.lean) proves

    Gₙ(i) = h² [ 2 D O(i)
                + (Rᵢ + Rₘ) O(i)/2
                + (Rᵢ − Rₘ) E(i)/2
                + (Aᵢ − Aₘ)/2 ].

The spring transmits an existing difference. The average restoring coefficient acts on that difference. Unequal restoring coefficients can drive a difference even when the local transverse fields agree, as can the difference in area coupling. All terms use the evolving fields.

## 2. Accumulate the imbalance

Both initial transverse differences are zero. Applying the existing [discrete memory theorem](LightDeflection/KickMemory.lean) gives

    I_N = Σ_{n<N} Gₙ
    O_{N+1} − O_N = I_N
    O_N = N I_N − Σ_{n<N} (n+1) Gₙ.

If the two sides eventually agree again, I_N tends to zero. This requires no assumed exponential decay or absolute convergence. It does not force every weighted sum to vanish.

**A result for the actual launch.** The [earlier onset proof](LightDeflection/MirrorOnset.lean) distinguishes three mirrored pairs at the entrance. [ForceReversal](LightDeflection/ForceReversal.lean) proves that for lateral j ≥ 2 and sufficiently small positive source strength, each of those pairs has O₂ = 0, O₃ ≠ 0 and G₁ = O₃. If its difference tends to zero, the signed sum of all G from index 2 onward tends to −G₁. The clearance premise remains open. These three pairs do not exhaust the detector aperture.

## 3. Recover the energy crossing a detector

For a crossing bond let i be the downstream end and l the upstream end. Use the real inner product ⟨x,y⟩ = Re(x conjugate(y)). For the raw field Vₙ = Iₙ. For a four-sample filter L, use the corresponding filtered E and O, and

    Vₙ = (L O)₁ − (L O)₀ + Σ_{k<n} (L G)ₖ

where O and G on this line denote the unfiltered quantities. The initial velocity of the filtered record can be nonzero because the window looks ahead. At each step define

    Uₙ = ⟨Eₙ(l)+Eₙ₊₁(l), Vₙ(i)⟩ − ⟨Eₙ(i)+Eₙ₊₁(i), Vₙ(l)⟩
    Bₙ = ⟨Eₙ(l)+Eₙ(i), Oₙ(l)−Oₙ(i)⟩
    mixed current = (Uₙ + Uₙ₊₁ + Bₙ₊₂ − Bₙ)/2.

The shared field supplies a phase-sensitive weight for the difference. This is why summing the force alone cannot determine the direction. Multiply by the C19 bond weight and the mean lateral distance of the endpoints, then sum over the crossing bonds. The mixed current gives the entire lateral moment by the reflection proof from Stage 14x.

[ForceCurrent](LightDeflection/ForceCurrent.lean) also moves the time difference onto the shared field by summation by parts. With Hₙ = Σ_{k<n}(Eₖ+Eₖ₊₁), it gives the following second form on each bond.

    Σ_{n<N} mixed current =
        Σ_{n<N} [⟨Hₙ₊₁(i), Gₙ(l)⟩ − ⟨Hₙ₊₁(l), Gₙ(i)⟩] + T_N − T_0

    Tₙ = ⟨Hₙ(l), Vₙ(i)⟩ − ⟨Hₙ(i), Vₙ(l)⟩ + (Uₙ+Bₙ+Bₙ₊₁)/2.

For a window use the corresponding filtered G in this formula. Both boundaries are necessary. Pointwise clearance alone gives no license to drop T_N on an expanding aperture.

[ForcePlane](LightDeflection/ForcePlane.lean) and [ImpulsePassage](LightDeflection/ImpulsePassage.lean) transfer both identities to the full finite aperture. The identity window reproduces the [original transverse reading](CARRIER_PASSAGE.md) exactly. The reference selector retains its four-frequency calibration limits.

## 4. Can a later contribution erase the lead?

Let Pₜ and Mₜ be the cumulative signed power and lateral moment at cutoff N on plane t. For each crossing the inequality |⟨u,v⟩| ≤ (|u|²+|v|²)/2 gives a nonnegative cost from the field values and centered differences. [ImpulseBudget](LightDeflection/ImpulseBudget.lean) sums the cost using absolute bond and detector weights. Let pₜ be its remaining time sum for power and mₜ the analogous sum for moment. These bound changes through **every later cutoff and the limit** whenever the costs are summable.

Choose a lateral coordinate z between the two centers. A sufficient test for inward direction from cutoff N onward, for one fixed positive source strength and positive impact coordinate, is

    P₂ > p₂                         P₄ > p₄
    M₂ − z P₂ > m₂ + |z| p₂
    z P₄ − M₄ > m₄ + |z| p₄.

Even the largest remaining allowed shift leaves the far center on the inward side of z and the near center on the other side. [ImpulseSign](LightDeflection/ImpulseSign.lean) proves more. Under the two summability conditions per plane and positive limiting powers, a strictly inward limiting two-plane slope is **equivalent** to the existence of some N and z satisfying this test. The tail bounds shrink to zero, so any strictly separated final centers must eventually pass it.

## 5. What we can conclude

* The earlier finite inequalities at cutoffs 30 and 31 imply a reversal for the raw transverse reading at a common sufficiently small positive strength. Under those explicit premises, continuous inward direction across those cutoffs is excluded. A valid certificate for that reading would have to start after 31. Those earlier inequalities are external inputs, not newly computed or kernel-proved data.
* There is no corresponding reversal result here for the four-sample selector. The first force imbalance and its possible cancellation alone give neither detector's final sign.
* The unresolved calculation is to establish late-time control of the crossing fields from the native update, and then evaluate the two signed margins. Summability of the nonnegative costs is sufficient. If it fails, signed cancellations may still permit a limit.
* The two-plane slope concerns one transverse channel at finite distances. Connecting it to the remote escaping energy of the coupled system remains a separate step. No Einstein coefficient or geodesic motion has been assumed.

See [V2 status](V2.md) for validation and scope.
