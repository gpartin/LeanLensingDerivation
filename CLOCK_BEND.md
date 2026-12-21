# What the clock gradient contributes to light deflection

19 December 2026 · [Light calculation](LightDeflection/ClockBend.lean) · [Newton application](Companion/NewtonOptics.lean)

**Result.** The nearer side of the chosen strip has the same ordering of phase rates before, during and after closest approach. The ordering is proved on the actual C19 background. The angle of the transmitted pulse remains open. The detector measures the field response to the gradient, which can reinforce or cancel as the pulse passes.

This calculation uses Paper 45 v40.5, the populated point history, the existing v3.7 action and the original symmetric light preparation. It differentiates at zero source on each finite record. No electron motion is inferred here.

## 1. Fix the strength using a measured clock difference

Let D(i) be the source derivative of the relative clock deficit, q = H g/S the positive rotation factor from [MassScale](LightDeflection/MassScale.lean), and α(i) = −q D(i) the existing phase profile. Let rₘ = (0,m,−m) and μ be the far clock coefficient. Newton's `adjacent_clock` and the existing derivative of the populated point history give

    m² [D(rₘ) − D(rₘ₊₁)] → μ/√2.
    Aₘ = m(m+1) [α(rₘ₊₁) − α(rₘ)] → A = q μ/√2 > 0.

The second limit follows because (m+1)/m tends to one. The factor m(m+1) exactly normalizes a one-link difference of the reference shape P(i) = −√2/|i|, where |i| is the lattice radius. It is independent of any light measurement. For m ≥ 1 define eₘ = α − Aₘ P. Its values at rₘ and rₘ₊₁ agree exactly (`exactLink`). P is set to zero at the origin by Lean division. The full correction retains the actual source value there.

## 2. Keep the off-axis field

For a shot reflected about label b, only the half-difference of α at a site and its mirror contributes to the explicit phase term. This cancellation holds inside the actual force before the detector sums (`antisymmetric`, `skewRead`). For P, write r and R for the two nonzero radii and y for the site's lateral label. The exact half-difference is

    −√2 b (b−y) / [r R (r+R)].

The original Green function ordering gives α(0,z+m,z−m) < α(0,z+m+1,z−m−1) for every integer z and positive integer m (`stripSign`). Thus the phase-rate contrast does not reverse on the outgoing side. At b = 2m+1 the two sites are mirrors. At z = 0 the correction vanishes in that contrast. The four-plane calculation works for arbitrary allowed cuts and retains all other corrections.

On that strip P = −1/√(m²+z²). For its continuous interpolation, the transverse derivative of the integral from −Z to Z is

    (2/m) Z / √(m²+Z²).

Multiplying by m and sending Z to infinity gives **2**. This is a geometric property of the reference field. It is neither the trajectory of a ray nor a deflection coefficient. We use the [existing phase antiderivative](LightDeflection/Phase.lean). The native measurement below uses discrete fields throughout.

## 3. Measure the whole pulse

Use the [shared phase force](SHARED_SHEAR.md) and [accumulated detector](ACCUMULATED_RESPONSE.md). For a phase profile p, drive(p) sums the directed χ–Ψ interaction on all neighbors with the phase difference p(j)−p(i), the actual control wave and the elapsed layer factor. Let R(F) denote the signed four-cut reading for force F. This uses the time weights, reflected half-differences, individual forward fluxes, plane separations and impact label.

    B = R(drive(P))
    Fₘ = drive(eₘ) + remaining coupled kick derivative
    Dₘ = R(Fₘ)
    converted optical slope = (Aₘ B + Dₘ)/√2.

This is an **exact finite identity** (`physical`), with no light trajectory substituted. Aₘ and B require only clock and control data. Dₘ retains the difference from the inverse-radius shape and all remaining force changes, including the direct χ spring. Combining these before bounding allows cancellation between them. The square-root estimate Eₘ in `exactBound` uses the actual optical kernel and the odd part of Fₘ on all four cuts. Aₘ B > Eₘ suffices for a positive inward reading.

The Newton companion proves that if B → B∞ and Dₘ → D∞ on the aligned family with m increasing, the scaled optical limit is (A B∞ + D∞)/√2. Eₘ → 0 would suffice to drop the second term. The proved decay of the phase value error at large radius does not imply that estimate after summation. The sign and size of the weighted response and the physical identification of an escaping pulse still require proof. The calculation assumes an independent calibration.

## Reproduction

Run `python -X utf8 verify.py --old` in LeanLensingDerivation and then `python -X utf8 check_newton_optics.py`. The second check rebuilds the two exact Newton inputs in a temporary directory against the Lensing environment. It checks their hashes because Adjacent.lean is local to the Newton checkout based at `67c9bc4b4597ee916459d38b4c2ce861e90a985e`. There is no dependency on Newton's material companion or its launch. The portable library and the Newton application are audited separately.
