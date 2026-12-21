# Where the pulse turns

[PulseResponse.lean](LightDeflection/PulseResponse.lean) resolves the weak-source change of the transverse carrier on any finite record of the existing symmetric shot. No positive asymptotic angle has been established.

Each lattice site stores the complex χ and Ψ field components. An internal wave observer compares the signal crossing successive planes using a shared clock and ruler. Lattice counts alone are not measured distances. The continuum interpretation as a deflection angle requires the escaping-wave and scale checks below.

## What changes at the launch

Use precisely the prescribed two initial layers. Keep the incoming Maxwell packet fixed. On the populated side vary three scalar arguments independently to differentiate the preparation.

* S changes the population |Ψ|² under the square root. `densityRate` keeps the source-site correction.
* P changes the unit complex multiplier advancing Ψ between layers. `seedPopulation` verifies that this rotation preserves the input population near zero. `measuredPhase` identifies the angular rate off the source with the existing [clock response](LightDeflection/ChargeReversal.lean). This is the loaded Ψ advance. It does not introduce another freely adjustable χ clock.
* R changes the initial χ data along the same point-source history, retaining its prescribed phase law.

The three arguments coincide in the physical run. The auxiliary directions are partial derivatives, not three new physical launches. There is no requirement that a separately perturbed initial state remain an equilibrium. From layer two onward every direction evolves with the full coupled rule, including the χ spring. This includes changes in Ψ induced by χ and vice versa. The decomposition is by cause at the input. It does not split each later local oscillation into independent amplitude and phase waves.

## What the receivers measure

Write q for the transverse χ amplitude, n for the force time and i for the site. Each directional kick F is the derivative along its input of

    q(n+2,i) − 2 q(n+1,i) + q(n,i).

`nativeKick` identifies this with the actual forcing and bond terms before differentiation. The first two transverse layers have zero derivative. `response` gives the resulting change at layer m as the sum over all n from 0 to m−2 of (m−1−n) F(n,i). The factor counts the subsequent updates during which the push changes displacement.

`detector` differentiates the signed transverse moment integrated across a plane with the forward control normalization held fixed. The reflection-even part drops out separately for every input. `remaining` identifies the [older residual](LightDeflection/SharedShear.lean) exactly as S plus R plus the difference between the full P response and its explicit phase drive. The [early phase cancellation](OPTICAL_GAIN.md) therefore does not extend automatically to the full P response.

## Why even a zero final impulse is inconclusive

For one directed bond, x and y are the two control amplitudes over time. Use F for the half-difference of the directional kicks at the site and its mirror, I(m) for their sum up to but excluding m, and ⟨a,b⟩ for Re(a conjugate(b)). Set T = x(N+1)+y(N+1)+x(N+2)+y(N+2). For N+1 recorded kicks, `pulseBond` gives the exact directed contribution

    ⟨y(N+1) − x(N+2), I(N+1)⟩
      + Σ(k=0…N−1) ⟨2[y(k+1)+y(k+2)] − T, I(k+1)⟩.

This sums the [adjacent-time cancellation](LightDeflection/Accumulated.lean) over the entire window. If the final impulse vanishes, the first term disappears. The second still measures how the running impulse lined up with the wave at each intermediate time. Both orientations, their C19 weights, the signed offsets and all four plane normalizations are retained by the existing readout.

## Test for sustained inward bending

For each input take the incoming slope minus the outgoing slope, multiplied by the impact offset. Each slope is the difference of its two normalized readings divided by their separation. Write S, P, R for those signed contributions. `split` and `physical` give

    light = S + P + R
    converted optical response = (S + P + R) / √2.

`radiusBound` bounds |R| by B, the square root of the product of the control and radial odd-force costs across the four cuts. Thus the light response lies between S+P−B and S+P+B. A strictly positive lower margin persisting on a convergent aligned family would give a positive limiting carrier response by `lowerLimit`. The margin is sufficient only. Failure of this absolute bound to be sharp would not rule out inward bending.

We have not established that margin or the sign of the exact sum on the escaping family. A finite window need not contain the complete escaping pulse. Positive surviving forward signal, control of omitted or converted radiation and stability under changes of cuts and windows remain necessary for a physical outgoing direction. There is no exchange of the weak derivative with an infinite-time limit, no matter calibration claim and no simulation.
