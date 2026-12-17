# Stage 14 · Where does the pulse go?

**The earliest signal goes forward. Its sideways reading is exactly zero.** This holds even when the leading site is off center. [Stage 14e](WAKE.md) proves an inward imbalance one update later for a weak positive source and an isolated leading site with offset b ≥ 2. The full off-center pulse still requires a longer observation.

The distinction matters for the [two local mode fractions](DYNAMIC.md). Finding a slow component at a site tells us something about how its fields are moving. It does not tell us how much work is being transferred to sites closer to the source.

## 1. Launch a finite patch and a control

[Packet](LightDeflection/Packet.lean) takes a finite set A of lattice sites. On the incoming side it uses the two Maxwell carrier layers inside A, and the common vacuum outside A. The other side starts with the existing rotating point-source solution at strength s. The cut is the diagonal plane i₁+i₂=c. Launch sites with depth greater than c are ignored. Both histories evolve freely after initialization.

The control replaces the whole incoming side by the same vacuum, χ=(0,0,19) and Ψ=0. It keeps the cut, the source, the clock and the update. We subtract its reading from the illuminated one.

* `compact` proves that on layers n and n+1 the histories agree outside a finite enlargement of A. Enlarge the patch n times by adding all 18 neighbors. This also allows a finite patch to be used on the infinite background without summing its entire energy.
* `dark` proves that the control never develops a transverse field. Its axial fields can move. Subtraction removes the independent contribution of the control and retains nonlinear interactions with the light.
* `spot` in [Tip](LightDeflection/Tip.lean) retains the live leading signal and the earlier exponential bound whenever the unique chain of predecessors reaches an illuminated launch site.

The sharp cutoff is a choice of initial data. It can scatter light, produce backward components and excite other fields. The truncated data need not remain a Maxwell eigenmode. A finite launch region gives no automatic end time at a detector.

## 2. Measure work across a bond

[Work](LightDeflection/Work.lean) starts from the same unrestricted advance used in the [evolving transition](DYNAMIC.md). For each complex component x, with time step h=1/19, the update gives an exact identity

    K(n+1) − K(n) = Re[acceleration(n+1) · conjugate(x(n+2)−x(n))] / 2
    K(n) = |x(n+1)−x(n)|² / (2 h²).

Use the neighbor-dependent part of the acceleration at site i due to j. The common factor 2w is removed, with w=2 on a face and w=1 on an edge. For the two fields the remaining terms are

    C(i,j) = χ(j) − adj(Ψ(i),W(j))/361
    P(i,j) = adj(χ(i),W(j))/361.

All fields on the right are at layer n+1. W is the native antisymmetric area of χ and Ψ. The operator adj moves a variation of that area onto a field component using the real inner product. Its signs are fixed by [Native.adjoint](LightDeflection/Native.lean).

For component k let F(i,j) be the real inner product of C and P with the corresponding two-layer field changes at i. [Current](LightDeflection/Current.lean) separates the part that changes sign under bond reversal

    J(i ← j) = w [F(i,j) − F(j,i)] / 2.

The symmetric part, the self terms and the on-site force stay in the local work. This is an explicitly chosen allocation of bond work. It is calibrated below. Uniqueness of a physical detector does not follow from the balance.

[Meter](LightDeflection/Meter.lean) and [Surface](LightDeflection/Surface.lean) prove the balance for every finite volume and time window. Internal transfers cancel in pairs. Summing over all field components gives

    change in native energy = signed work entering across the surface
                              + local work and change in stored potential.

The last term is kept explicitly. Exact conservation of the sampled nonlinear energy would require additional control of that term. The single polarization reading below is distinct from the all-component balance.

## 3. Set up the directional detector

The beam travels along (0,1,1). Choose (0,1,−1) as the sideways direction. Both axes have the same length. Positive impact b means that i₁−i₂=b on the beam centerline. For b>0 a negative sideways direction is toward the source in this plane.

At a detector site sum the incoming work multiplied by the displacement **from the neighbor to the site**, projected onto each axis. Add the readings over a finite set of sites D and N updates, then subtract the control. Call the results T for sideways and S for forward. We use T/S only with positive S. This is a local current direction measured over the aperture. The closed surface energy balance is a separate check.

[Calibration](LightDeflection/Calibration.lean) proves positive forward work and zero sideways work on the original Maxwell carrier for sufficiently small positive wave number. The infinite plane carrier supplies constant positive forward work at a site forever. Its all-time forward sum diverges, which explains why it could not serve as a finite pulse.

[Mirror](LightDeflection/Mirror.lean) uses Gravity's exact C19 Green function symmetry. Reflection interchanges axes 1 and 2 while preserving the incoming phase. [Aperture](LightDeflection/Aperture.lean) checks the following controls for every observation length and every component.

| Preparation and detector | Check |
| --- | --- |
| Both reflected about the source | T changes sign and S stays the same |
| Both symmetric about their common beam axis, source off | T is exactly zero even at nonzero impact |
| Both symmetric about the source axis, source on | T is exactly zero at all times. The entire sideways series sums to zero |

The last result allows equal and opposite bending across a centered beam. It does not test the inward sign on one side.

## 4. Catch the earliest arrival

[TipMeter](LightDeflection/TipMeter.lean) and [Gate](LightDeflection/Gate.lean) consider a site with depth c+2(n+1) whose predecessor chain ends in A. Only the bond from offset (0,−1,−1) can bring it transverse work on that step. The arriving bond is parallel to the beam. The exact transverse kinetic increment is positive.

The detector at that site reads zero before arrival. Including the first arrival, it reads S>0 and T=0 in the launched component k=0. The derivative of T/S with respect to source strength is also exactly zero there. Moving the detector arbitrarily far away while keeping the observation time fixed eventually misses the signal entirely.

This is why the local 18.45% and 2.82% fractions from the plane calculation cannot be used as a detector weight. The first possible change can travel straight while later energy takes a different direction.

## 5. Bound what arrives later

[Variation](LightDeflection/Variation.lean) differentiates the actual finite histories through the rotating preparation, nonlinear advance, work and matched detector. For symmetric launch and aperture at any impact the baseline T(0,N) vanishes. At positive baseline forward work the finite response simplifies to

    derivative of (T/S) at zero = T′(0,N) / S(0,N).

[Complete](LightDeflection/Complete.lean) specifies the remaining estimates. For each tick n, bound both the absolute work sample and its absolute source difference quotient near zero by a summable sequence. Use B(n) for sideways and C(n) for forward. With these hypotheses the full records converge and the source derivative can be summed term by term. Lean bounds the error in T′ by the unsampled sum of B.

[Inference](LightDeflection/Inference.lean) gives a sign test for positive impact. First require S(0,N) to exceed the remaining sum of C. This certifies a positive full forward total.

| Finite lateral derivative T′(0,N) | Full weak-source direction |
| --- | --- |
| Less than minus the remaining sum of B | Inward |
| Greater than the remaining sum of B | Outward |
| Within those bounds | Undecided |

**The estimates B and C are hypotheses.** The exponential bound on the moving leading edge compares different sites. The needed estimates concern successive times at the same aperture. Applying the first bound to the second problem would be invalid.

## 6. Follow the remaining transfer

[Stage 14f](PASSAGE.md) separates the direct χ term shared by adjacent updates from the coupled work. It gives fixed-strength tests using chronological cancellation or local square bounds, plus a two-plane launch that distinguishes opposite incident waves.

## What remains

For a specified offset beam and downstream aperture, derive local decay or cancellation for the later responses on the moving transition. Compare the later sideways response with the positive margin in `lateCriterion` and prove positive forward work over the whole observation. Evaluate the later difference between the original and reversed two-plane releases. Their early lateral contributions cancel exactly. Establish how the measured component relates to total outgoing radiation, including aperture losses and motion in the other transverse direction. No simulation or geodesic prescription enters these proofs.

Run `python verify.py` and `python check_pins.py` from the project root. The source modules use the namespace `LightDeflection.Dynamic`.
