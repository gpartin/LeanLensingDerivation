# The first interior response points inward on one upstream plane

[PulseWake](LightDeflection/PulseWake.lean) and [PulsePhase](LightDeflection/PulsePhase.lean) describe the first interior response. They use the tandem Maxwell launch, the populated history and the coupled Paper 45 v40.5 equations from the V3.7 action. These are local Lean results with no simulation.

**What changes behind the front?** The [first two updates](PULSE_FRONT.md) left only stored energy at the recording boundary on these two planes. At the third update, remove the endpoint terms using [the existing cancellation](PULSE_TAIL.md). The nearer plane now has a strictly inward interior first moment. The next plane still gives exactly zero for that part of the record. Under positive forward readings, the line between these partial responses therefore slopes outward. The sign of the complete pulse remains open.

## What the detector measures

Each lattice site stores complex χ and Ψ fields. The detector uses the transverse χ carrier. It weights transfers across the entire plane by lateral position relative to the launch axis. The response is the derivative at zero source strength, with all three changes of the [initial fields](LightDeflection/PulseResponse.lean) and their induced motion included. A negative signed moment means an inward shift for this orientation. Converting the numerator to a displacement requires dividing by the forward control reading. The layer numbers below label the stencil. An internal observer still needs the χ clock and ruler to assign physical intervals.

Let j be the launch tip, D its depth and b its lateral coordinate. Assume b > 0 and D + 6 < 0. The latter keeps the active two-hop paths upstream of the source so that the exterior clock law applies. For every recording length N ≥ 3 use cutoff K = 3, even when N is much longer. Extending the recording does not extend this early sum.

## How the sign is fixed

1. **Remove the end terms.** For a crossing from site i to neighbor l, let w be its stencil weight and let g be half the difference between the weak derivatives at l and its mirror. Write x for the zero-source transverse χ field and ⟨a,b⟩ for the real part of a times the conjugate of b. Finite propagation and the time sum give exactly w ⟨x₄(i), g₃(l)⟩ at the D + 5 plane. `PulseWake.relay` proves the corresponding rule for any eligible cutoff.
2. **Add every spring.** The control waves at layer 3 are nonnegative real multiples of one complex amplitude. This follows from the [two-hop expansion](LightDeflection/TwoHop.lean) including the centerline. If no path arrives, its derivative also vanishes. The [mirror ordering](LightDeflection/PathOrder.lean) then makes each extra spring reinforce or leave unchanged the signed crossing. The full spring moment S is strictly negative.
3. **Bound the coupling.** The next transverse field is the spring sum minus the χ–Ψ area term. The two force rows give |Ψ₀| ≤ |χ₀|/2 at layer 3, where subscript 0 labels the transverse component. The axial magnitudes obey |Ψ₂| ≤ 8 and |χ₂| ≤ 18 by the bath and [rim estimates](LightDeflection/PairRim.lean). Thus the correction has magnitude at most 8(8 + 18/2)/361 = 136/361 times the spring amplitude. The bound applies to amplitude. It gives no transmitted energy fraction.
4. **Control the phase.** The [relative clock derivative](LightDeflection/BodyBeat.lean) and [bath matter formula](LightDeflection/PushLaunch.lean) give the imaginary part of the path response. On the near side its mirrored difference has absolute imaginary part at most 3/2 times its real part. Reflection supplies the far side. Projection can therefore cost at most a factor of two. Even allowing the worst sign, the correction at each crossing uses at most 272/361 of the spring moment magnitude.

For the full plane at D + 5, `PulsePhase.margin` and `inward` give **M ≤ (89/361) S < 0**, where M is the coupled interior numerator through update 3. The fraction is a guaranteed lower bound on the retained magnitude. It gives no deflection angle. `normalized` states the additional forward-positivity hypothesis explicitly.

At D + 6 the numerator vanishes before normalization. More generally `edgeNumerator` proves zero at every depth at least D + 2K for the interior through update K ≥ 1. At maximal reach the only possible contributing sites are on the centerline, where mirroring changes nothing.

## What remains

The result does not include later updates or the two endpoint terms in a complete reading. The next comparison must combine those terms with the signed interior on both planes and control the forward denominators. A fixed early cutoff cannot supply a distant outgoing direction. The full incoming and outgoing measurements and independent matter calibration are still needed to decide the coefficient.
