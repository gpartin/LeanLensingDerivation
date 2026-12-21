# How the Ψ clock changes the early light signal

[Lean proof](LightDeflection/PulseOverlap.lean) · [Earlier local response](PULSE_REGULATION.md)

**The changing axial Ψ overlap at D + 5 strengthens the inward contribution to both early detector numerators.** The phase difference is included. The sign of the full angle remains open. The nearer reading can move farther inward than the farther reading, which would tilt the line between them outward.

The calculation uses the populated two-site Maxwell launch, complex χ and Ψ, Paper 45 v40.5, the V3.7 action and the centered step 1/19. D is the depth of the launch. The signs use a positive lateral offset and D + 6 < 0. Both detectors are upstream. This is the derivative at zero source strength for a record of three updates after the two starting layers. Physical distances still require the χ-regulated ruler.

## Two sites and one phase difference

The earlier [local calculation](LightDeflection/PulseRegulation.lean) measured how the Ψ population changes the force at D + 3. Here we follow how one site drives another through the area term. A site holds a vector with complex components. Its axial component points along the prepared background. Transverse components point across that axis.

Take the axial Ψ component at the receiving site i, conjugate it and multiply it by the axial component at a neighbor l. Its real part measures alignment and its imaginary part measures the phase difference. At zero source the product is the control population B₀. The derivative of this product on time layer 3 is

    H(a,b) = (a+b)/2 + ⅰ q (a−b)/2
    q = (3/2) PulsePhase.ratio,    0 ≤ q ≤ 9/4.

Here a and b are the two local derivatives of Ψ population with respect to source strength. The imaginary unit is ⅰ. The [clock proof](LightDeflection/BodyBeat.lean) supplies the beat derivative for three steps. The [layer-two phase calculation](LightDeflection/PulsePhase.lean) fixes the reference ratio. This is why the clock factor changes with the time layer. A source site has a distinct derivative. If a bond touches it, its transverse light amplitude is still zero at this time, so the proof treats it separately.

## Which neighbors count?

Let h be half the population derivative difference across the beam's mirror. Let i⁻ be the neighbor one long diagonal step back from i. At depth D + 5, the other neighbors carrying light lie on the centerline and their own h vanishes. Both path orders still contribute to the receiving site's response. The sum of their control weights and the diagonal weight gives the factor 3/2 below.

Write z for the control transverse χ field at i⁻ on layer 3, and y for half the difference of the transverse χ derivatives across the mirror. The exact update is

    g = 2/361,    f = 1 + B₀/361
    V = g H(3 h(i)/2, h(i⁻)) z / 361
    y₄(i) = f g y₃(i⁻) + V − T(i).

T is the mirror-odd derivative of the remaining product of conjugated axial Ψ at i, axial χ at the neighbor and transverse Ψ at the neighbor, summed with the actual C19 weights and g/361. The proof retains this term. The full control field at the receiver is used to project V, including its phase.

The clock bound implies the magnitude of H is at most 5/2 times the absolute value of its real part for the paired slopes here. [PulseWake](LightDeflection/PulseWake.lean) bounds the departure of the control from the spring contribution by 136/361 of its size. Multiplying the two bounds gives 340/361, strictly less than one. Thus this change in phase cannot reverse the projected axial contribution. The source-kernel bounds and the strictly nonzero earlier moment make the summed sign strict.

## Two readings and the remaining comparison

Let A and C denote the lateral moments of the additional axial response (f−1) g y₃ + V projected onto z and onto the actual received control field, respectively. The proof gives

    A < 0,    (2103/130321) A ≤ C ≤ (63/130321) A < 0.

In the doubled numerator convention, add (5/4) A − 9 C to the previous near partial moment and 9 C to the previous far partial moment. Both changes are strictly inward. Call the updated partial moments N and F.

The theorem `records` reconstructs each original numerator independently. J is the remaining D + 3 interaction, Q the D + 4 signed layer moment, and I(T), P(T) the two projections of T using the same weights as A and C.

    near = N + J + 9 Q − (5/4) I(T) + 9 P(T)
    far  = F + Q − 9 P(T)

R is the control near forward reading divided by the control far forward reading. Both forward readings are positive. The exact inward test is

    J + (9−R) Q − (5/4) I(T) + 9 (1+R) P(T) > R F − N.

For R ≤ 7, an inward slope requires the left side to exceed 0.008 times the magnitude of the earlier inward moment O from [PulseSlice](PULSE_SLICE.md). This is a conditional necessary bound. The proof does not put the actual R in that range. The bound concerns a signed derivative, not a fraction of energy.

The next unresolved terms are J, Q and the transverse product T. A sign for this upstream record would still leave the normalized direction throughout passage, the outgoing signal and the independent matter calibration to be established. The calculation uses no simulations or imposed light trajectory. It neither proves nor excludes Einstein's coefficient of four.
