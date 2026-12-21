# Comparing the matter and light measurements

[Lean](LightDeflection/MatchedResponse.lean) · Paper 45 v40.5 / V3.7

**Four remains undecided.** These are finite-record results for the reference experiment. The local background corrections below enter as inputs. No simulation or alternative launch is used.

## Stage 2 · Matter alone

Consider a bond between two neighboring sites. Write x and y for one component of the two source-off exterior areas χ ∧ Ψ, and p and q for the corresponding changes under the weak source after subtracting the mirrored variation. A change can turn a complex number or stretch it. At x ≠ 0 these two rates are

    h(x,p) = Im(conj(x) p) / |x|²
    d(x,p) = Re(conj(x) p) / |x|².

The proof uses the measured variation itself. The turn h minimizes the squared discrepancy for a rotation at each site and the weighted cost on the whole patch. For two nonzero endpoints the exact change in the bond current before the directed weight and sign is

    Im(conj(x) q + conj(p) y)
      = (h(y,q) − h(x,p)) Re(conj(x) y)
      + (d(x,p) + d(y,q)) Im(conj(x) y).

A common turn cancels. Stretching contributes only through an existing bond current. At x = 0 retain Im(conj(p) y), and at y = 0 retain Im(conj(x) q). Both zero gives zero. Dropping these terms could lose motion at the boundary. Mirror symmetry of the total free current does not require each bond current to vanish.

Theorems `gradient`, `bond`, `remainder` and `fullCalibration` sum this identity with the actual directed C19 weights. The measured matter average is the difference of the two endpoint currents, times the squared baseline and squared measured clock factor, divided by the update count. Theorem `matter` bounds the error of using the phase part alone via the two residual costs. The sign depends on how the two endpoints change.

The Newton companion at 67c9bc4 gives a short rebound after taking the small-probe limit first. Its factor four compares doubled amplitudes. That calculation cannot supply the positive long-window average of this fixed probe.

## Stage 3 · Four receivers

Use the existing [signed optical response](SIGNED_COEFFICIENT.md). For depth k, R(k) includes both directions, the four signed plane responses and all returns up to the cutoff. It is a source sensitivity. Let D cover the entire finite support, B be the impact label, and F(z) = z / √(1+z²).

    M(m) = (R(0) + … + R(m−1)) / m,   1 ≤ m ≤ D
    F(D/B) min M ≤ X ≤ F(D/B) max M

Theorem `light` proves the bounds from the decreasing positive geometric weights by summation by parts. Signed cancellations occur before taking extrema. This bound can be conservative if the first few depths have atypical means. It does not identify a positive escaping signal by itself.

## Decision

With A the measured matter average and X the measured optical response, the converted readings are

    K = A/(4√2) + δK
    L = X/√2 + δL
    L − 4K = (X − A)/√2 + δL − 4δK.

Use independently determined shifts from the same local radiation and expansion approximation, including any omitted drift. Zero shifts give the reference alone. The code accepts arbitrary signed shifts and does not establish their size. Theorem `Reading.gap` bounds the last expression on a common aligned sample. `Reading.coefficient` gives the ratio when both pairs of bounds converge and the mass limit is positive. `Reading.excludes` rules out four if the gap interval stays a fixed distance from zero with a finite positive calibration. A single finite mismatch or overlap decides neither case.

What remains is to control the actual late endpoint change per update for the localized body and the signed depth averages for escaping light at the required accuracy, with the same independently bounded background corrections. The finite results do not establish either limit, or justify interchanging them.
