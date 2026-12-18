# Route B · From global impulse to a moving beam

**Question.** Does a weak, off-center source leave escaping light headed inward? We can compute the signed direction of the energy in the launched transverse χ component from two exact sums. The weak-source direction at finite time is well-defined in the range below. A sustained inward sign has yet to be established.

## The measurement

Keep the same native two-site preparation, phase π/3 and shared-action time update with step 1/19. The reference with source strength s = 0 retains the populated medium. It has lateral symmetry. The matched blank has zero energy in this polarization. See [launch](LightDeflection/LaunchScores.lean) and [energy](LightDeflection/CarrierEnergy.lean).

Let j be the tip at launch and i a lattice site. We use the two perpendicular coordinates of equal lattice scale

- X(i) = depth(i) − depth(j), with depth(i) = i₁ + i₂ along the beam.
- Y(i) = lateral(j) − lateral(i), with lateral(i) = i₁ − i₂. Positive Y points inward for this positive-offset launch.

A cutoff tₙ keeps every site at depth at least tₙ, across the full width. Take depth(j) < tₙ ≤ depth(j) + 2n for n ≥ 1. It can move, for example at a fixed positive fraction of the maximum front speed. A fixed cut also works algebraically but can retain energy near the source. The readout is the slope from launch to the energy centroid. It is Σ YE / Σ XE in this region, since the two normalizing energies cancel. E is the positive time-pair energy, including links. This is a spatial direction in lattice coordinates. Identifying it with an outgoing Maxwell scattering angle requires control of mode content and the dependence on the cutoff.

## What cancels

For a coordinate R, let a(d) = R(i+d) − R(i) and xₙ(i) = χ(i,n)₀. The subscript denotes the first component. Write u·v = Re(u v*) and w(d) for the C19 neighbor weight. The current uses

    [x,y](i,d) = x(i)·y(i+d) − y(i)·x(i+d)
    K_R(n) = Σᵢ Σ_d a(d) w(d) [xₙ,xₙ₊₁](i,d) / 4

The sum includes every site reached by the two-site preparation with one enclosing layer. Outside it the transverse field and its relevant currents vanish. K is a discrete momentum of this polarization. No conservation of the full system's mechanical momentum is postulated.

[GlobalImpulse](LightDeflection/GlobalImpulse.lean) substitutes the native χ update. The [spring identity](LightDeflection/SpringBoundary.lean) pairs reverse links and the enclosing layer kills the exposed terms. This works for either direction, exactly. Gradients still affect the evolved fields. With q evaluated at k+1, h = 1/19, A the existing χ–Ψ area force and L the [local rate](LightDeflection/LateralDrive.lean),

    L(i) = −|Ψ(i)|² − 3 (|χ(i)|² − 361)⁵ / 19⁸
    T_R(k) = K_R(k+1) − K_R(k)
           = h² Σᵢ Σ_d a(d) w(d) / 4
               × { [L(i+d) − L(i)] x(i)·x(i+d) + [x,A](i,d) }

[GlobalForward](LightDeflection/GlobalForward.lean) proves K_X(0) > 0 using the original orientation test. [GlobalLaunch](LightDeflection/GlobalLaunch.lean) proves K_Y(0) = 0, T_R(0) = 0 for all strengths, and K_Y(n) = 0 for all n when s = 0.

## From force to direction

The [current identity](LightDeflection/GlobalCurrent.lean) turns the sum of bond currents into K_R(n) + K_R(n+1). [GlobalMoment](LightDeflection/GlobalMoment.lean) uses the local energy balance. Let M_R be the all-site sum of R times energy, W_R the sum of R times the signed energy exchange into this component on one update, and B_R(n) the moment below the cutoff at n.

    M_R(n+1) − M_R(n) = K_R(n) + K_R(n+1) + W_R(n)
    C_R(n) = M_R(0) + Σ_{k<n} W_R(k) − B_R(n)
    F_R(n) = 2n K_R(0) + Σ_{k<n} [2(n−k)−1] T_R(k) + C_R(n)
    slope(n) = F_Y(n) / F_X(n)

[OutgoingMoment](LightDeflection/OutgoingMoment.lean) proves the integer weights and the subtraction exactly. The newest impulse acts once. Each extra update counts it twice more. An exchange can change the center of brightness without transporting that energy across the beam. The omitted region may contain returning, slow or trapped energy.

## Is the denominator positive?

Yes, at every positive update for every allowed cutoff in a single neighborhood of zero source strength. [ForwardVisibility](LightDeflection/ForwardVisibility.lean) reuses [spot and atTip](LightDeflection/Tip.lean) and [the nose geometry](LightDeflection/BrightPlane.lean). Even if χ vanishes at the tip, Ψ must then be live there. The arrival equation requires a nonzero area term. The nonzero background matter amplitude forces a nonzero preceding χ on the back link. Either the local time difference or that link has strictly positive energy. A site at positive forward distance thus contributes to F_X. This proof gives no uniform energy floor as time increases.

[OutgoingControl](LightDeflection/OutgoingControl.lean) also gives F_Y = 0 at every cutoff and time for s = 0. With a weak positive source the signed value must be determined anew.

## The sign test and its limits

For any proposed positive inward slope b, set D_b(n) = F_Y(n) − b F_X(n). [GlobalDecision](LightDeflection/GlobalDecision.lean) proves the exact equivalence between a slope above b and a positive D_b. If D_b(n) ≥ m(n+1) eventually for some fixed m > 0, the centroid stays above b and at least m/2 energy lies where Y > b X beyond the cutoff at every sufficiently late time. The bound uses the [causal width](LightDeflection/FlightCone.lean) and positive energy. No assumption about trajectories or convergence is required for this implication. This margin is sufficient. A positive slope alone may involve vanishing energy.

For a limit, let cumulative signed transfers tend to U_Y, U_X and C_R(n)/n tend to c_R. With a positive limiting forward rate, [MovingBearing](LightDeflection/MovingBearing.lean) gives

    limiting slope = (2 U_Y + c_Y) / (2 K_X(0) + 2 U_X + c_X).

The proof uses time averages. [GlobalBearing](LightDeflection/GlobalBearing.lean) treats a fixed plane with depth measured from the plane. The moving-cut result measures depth from launch. [EscapeCone](LightDeflection/EscapeCone.lean) and [EscapeSign](LightDeflection/EscapeSign.lean) bound energy in the retained region and allow a positive forward rate to imply a uniform energy floor.

### Why a raw global sign is insufficient

In (forward, inward) coordinates the pairs (3,9) + (−1,−8) and (9,−3) + (−7,4) both total (2,1). Both have squared lengths 90 and 65 respectively. The forward contributions point to opposite sides. The theorem `momentumAmbiguity` is only a kinematic example. It shows why identifying the transmitted sign from the aggregate needs additional information. Neither allocation is presented as a native solution.

## The next actual estimate

For the existing off-center launch, take a moving cut with positive speed strictly below the nose speed. Bound the combined weighted tilt and area sum, signed exchange and omitted moment for all late times, retaining their cancellations. The zero-strength symmetry removes the lateral baseline. The first target is the sign and growth of D₀ at weak positive strength. Test a positive b only if the growth allows it. Establish which propagating components the surviving sector contains and its stability under reasonable changes of cutoff. A changing selection of modes can change a centroid. The proof establishes neither sustained inward bending for the actual source nor the Einstein coefficient. The earlier screen estimates were not used. No simulations were run.
