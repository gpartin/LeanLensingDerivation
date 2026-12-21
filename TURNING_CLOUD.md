# Stage 15C · Does a turning cloud force the core to fall?

**Charge, concentration and a turning field do not fix a universal acceleration.** For any chosen finite observation time, the full nonlinear C19 equations allow a family with unit excess matter-phase charge, nonzero transverse charge and a forced change of internal direction. The starting site can retain more than 0.99 units throughout that interval while the charge-center acceleration responds arbitrarily weakly to the source.

This is a control on the inference from [Stage 15B](BODY_CALIBRATION.md). It leaves the matched broad-probe surface result intact. Identifying an isolated electron requires an additional physical selection argument.

## 1. The native calculation

Use Paper 45 v40.5 / V3.7, complex three-component Ψ and χ and the centered update h = 1/19. L collects the 18 weighted center-minus-neighbor differences. At the middle time layer set p = Ψ, c = χ, W = c ∧ p, S = |c|² + |p|². The brackets below are the Hermitian pairing, conjugate-linear in the first entry. Remove the scalar on-site acceleration to isolate the interaction R.

    R = (Ψ₊ − 2p + Ψ₋)/h² + S p
    R = −(2/361) adj(c, L W)
    ⟨c,R⟩ = 0
    ⟨p,R⟩ = −(2/361) ⟨W,L W⟩

The component proof uses the native equations and the full changing χ history. No direction of motion is assumed. [CloudTurn](LightDeflection/CloudTurn.lean)

At a nonzero localized interaction peak, a field cannot everywhere match the weighted average of its neighbors. The precise argument takes the rightmost maximizer of |W|², which exists when W decays at infinity. At least one neighbor has a smaller value. Positivity of all C19 weights gives

    0 < L |W|² ≤ 2 Re ⟨W,L W⟩.

Thus Re ⟨p,R⟩ is strictly negative at that peak. A scalar centered response Ψ₊ + Ψ₋ = k p would make R parallel to p. Where ⟨c,p⟩ ≠ 0 this would force R = 0, a contradiction. The conclusion applies to any one such three-layer window. It permits internal precession, deformation, and sites with zero Hermitian overlap. It gives no spatial direction of free fall. [CloudPeak](LightDeflection/CloudPeak.lean)

### What actually moves charge?

Let ρ be the excess of the Gauge matter-phase charge over the axial comparison. Define T = p ∧ R. An exact determinant identity and the earlier continuity law give

    ⟨W,T⟩ = ⟨c,p⟩ ⟨p,R⟩
    ρₙ₊₁ − ρₙ = h Im ⟨p,R⟩
                = h Im (⟨W,T⟩ / ⟨c,p⟩)   when ⟨c,p⟩ ≠ 0.

The middle line remains valid at zero overlap. The field equations force a **real** projection at a strongest site. Charge changes depend on an **imaginary** projection. A change of internal direction can therefore occur without appreciable charge transport. [CloudRotation](LightDeflection/CloudRotation.lean)

## 2. Separating the field tail from the charge

The finite propagation argument in [Packet](LightDeflection/Packet.lean) and the [Stage 15B charge law](LightDeflection/BodyCharge.lean) imply a sharper support bound. If both launch layers match an axial comparison outside A, the charge on the pair (n+1,n+2) is unchanged outside the n-step expansion of A. The newly reached sites have zero old wedge, so their first incoming field change cannot yet change their charge. All signed excess charge is accounted for one layer behind the field limit. [CloudLag](LightDeflection/CloudLag.lean)

For a launch matching the populated bath ahead of the tip and satisfying the existing amplitude and radius bounds, the older [diagonal arrival](LightDeflection/Edge.lean) and [contraction](LightDeflection/Front.lean) proofs also apply. Along the fastest forward ray the sum of the magnitudes of χ₀ and Ψ₀ components (component index zero) stays positive and is at most its initial value times (1/20)ⁿ. These amplitudes are summable. For the trial below it suffices to take f = g = 1 ahead of the site and 0 < |g(j)| ≤ 1. The tail can reach arbitrarily far. The bound covers this ray only and gives no bound on the trailing field energy. [CloudFront](LightDeflection/CloudFront.lean) and [CloudLaunch](LightDeflection/CloudLaunch.lean)

## 3. An exact family with fixed total charge

Use the same populated gravitational history as the lens. The real profiles f and g multiply χ on the two input layers of both the trial and its axial comparison. They may include a surrounding dent. Require g(j) ≠ 0. No condition binds these profiles to the core. The nonlinear update evolves both fields freely after release.

Write x and y for the bath's two axial matter amplitudes at site j, P = |y|² > 0. For a real preparation parameter t, the trial matter vectors at j are

    previous = (−i t, 0, x − i (h − t²)y/P)
    current  = (   t, 0, y).

All other matter sites match the comparison. The previous axial amplitude adjusts with the source through y and P to keep the initial charge fixed. The added transverse charge is t²/h and the added axial charge is 1 − t²/h. Both are positive in our range 0 < t < 1/19. The sum is exactly one, independent of source strength. This construction varies the internal preparation and does not fix energy, inertial mass or an electron spin state. [CloudTrial](LightDeflection/CloudTrial.lean)

The release wedge is nonzero only at j. The peak proof therefore forces a nonscalar centered Ψ response there. The [three-layer obstruction](LightDeflection/BodyObstruction.lean) forces a transverse χ component somewhere at the next tick. These two facts are combined in **bothTurn**. They describe internal changes and do not identify a bending direction.

## 4. Finite-window result

For a fixed spatial readout u, let X be the signed charge center from [BodyMotion](LightDeflection/BodyMotion.lean) and aₙ(t,s) its centered acceleration, with s the source strength. The tested slope is ∂ₛ aₙ(t,0). This also differentiates aₙ(t,s) − aₙ(t,0).

* At t = 0 the trial is axial. Its currents vanish exactly at every update for weak s. Its charge stays at j.
* The initial layers are jointly continuously differentiable near (t,s) = (0,0). The populated bath gives P > 0. Each native update involves only finitely many sites and smooth field operations. [CloudSmooth](LightDeflection/CloudSmooth.lean) and [CloudJoint](LightDeflection/CloudJoint.lean) lift the earlier single-source variation proof to both parameters.
* The total charge denominator is one. At each finite n the acceleration is continuously differentiable in both parameters. Its source derivative tends to zero as t approaches zero. [CloudSlope](LightDeflection/CloudSlope.lean) and [CloudResponse](LightDeflection/CloudResponse.lean)
* The sum of the absolute differences between the excess charge and a unit point charge tends to zero over the entire causal region. Outside it the difference is zero. This controls cancellation between positive and negative excesses. [CloudRetention](LightDeflection/CloudRetention.lean)

**[stage15C](LightDeflection/CloudTest.lean)** proves that for every finite horizon N and positive tolerances a and b, there exists one nonzero t giving |∂ₛ aₙ(t,0)| < a at every tick through N. For all sufficiently weak sources the same t gives unit total excess, both forced internal changes at release and total absolute charge error below b through N. The site retains more than 1 − b units. No simulation or tangent substitution for the trial is used.

**belowSurface** sets b = 0.01. For any fixed positive conversion L chosen before the preparation, one can make |∂ₛ aₙ|/L smaller than 0.34288. This is a counterexample to assigning the matched surface number to every concentrated, turning charge. L is not derived as a physical mass conversion. The earlier 0.34288 to 0.34289 interval describes the specified broad surface measurement.

## 5. Limits and next question

The order is **choose N, then choose t**. The proof supplies no uniform positive transverse fraction, numerical minimum lifetime or single orbit localized for all time. Charge concentration does not imply bounded χ energy or a co-moving cloud. The native readout u is fixed. An internal observer still needs wave-defined time and distance, together with a normalization at matched physical scales. No continuum mass, geodesic law or Einstein deflection coefficient follows.

The next discriminating test is to select a mobile branch independently of gravity. Require a nonvanishing transverse share as the horizon grows and derive its inertial response to a small launch momentum in the source-free system. Track signed charge and surrounding field energy together. Compare the source response of that same branch at fixed preparation with its independently measured inertia. The near-axial control here need not pass such a mobility test.

## Verification

The local build and compiled axiom audit passed for 281 modules, including 61 new theorems across 13 modules. All 15 dependency pin checks passed. Run `python -X utf8 check_pins.py` and `python -X utf8 verify.py` in the lensing project. No simulation, remote publication or framework change was performed.
