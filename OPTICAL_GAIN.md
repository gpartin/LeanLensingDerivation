# Which part of the clock change alters the light reading?

[Lean proof](LightDeflection/OpticalGain.lean) · [Clock normalization](CLOCK_BEND.md)

**The explicit phase term gives zero first-order change in intensity at the first off-axis sites tested, even where the full light response is strictly stronger on the near side.** A change in the strength of the populated background accounts for that early difference. This distinguishes two terms in the same source response.

## Why a phase shift can be invisible

The measured intensity of a complex amplitude u is |u|². Its first change for a perturbation v is twice the real inner product of u and v. Picture u as an arrow. A small rotation moves the tip sideways. The arrow's length is unchanged to first order.

For the existing tandem launch, take a site i whose depth is at least the launch depth plus two and whose lateral label differs from the launch center. At layer 3 the source-free field there is the common complex launch amplitude times a real path sum. On each incoming bond the layer-2 area coupling has that same phase up to a real multiplier and one factor of the real propagation gain. The phase part of the kick multiplies this by the imaginary unit. It is therefore perpendicular to the original field, irrespective of the sign or size of the phase-rate differences. The initial phase kick is zero. Theorems `contact`, `quadrature` and `zeroPhase` establish the cancellation for every real phase-rate profile, including the measured clock profile and the inverse-radius reference.

## What produces the early signal

The [path derivative](LightDeflection/PathDifferential.lean) retains the changes of background |Ψ|² at the receiving site and each contributing neighbor, including the special source-site term. The full intensity derivative is the product of twice the squared launch magnitude, the control path sum and the sum of these path derivatives. Theorem `strict` reuses [powerStrict](LightDeflection/PathOrder.lean) at the two reflected sites with positive launch offset. The phase contribution vanishes on both, while the remaining response is strictly larger on the near side.

## Why the complete pulse still matters

For any symmetric shot the signed response of a recorded bond to a phase profile is a sum over force times n and neighbor directions d. Write a for the reflected half-difference of the profile, K for the [finite time weight](ACCUMULATED_RESPONSE.md), C for the complex area coupling, h for the time step and w for the neighbor weight. Each summand before the outer crossing factors is

    [a(neighbor) − a(site)] × 2(n+1) h² w × Im(K conjugate(C)).

The last factor is signed. Aligned complex values give zero. `linkGain` and `atCut` retain both orientations, the transverse offsets and the actual forward normalization. Each of the four planes uses its own such reading. Later contributions can be visible when the relative phase changes, even if the first local intensity derivative was zero. The result is specific to the explicit phase part of the force. It does not identify all of the remaining force with a density term at later times.

A local intensity imbalance does not establish a persistent change of direction. The signed four-plane contribution of the remaining forces is still needed to decide the asymptotic deflection. No matter acceleration, simulation or unproved ray equation enters this check.
