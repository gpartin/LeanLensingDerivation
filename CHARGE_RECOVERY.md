# Three inward transfers erase the initial outward displacement

[Previous charge result](CHARGE_TURN.md) · [Lean proof](LightDeflection/ChargeRecovery.lean) · [Coefficient certificate](check_recovery.py) · [Independent derivative check](check_recovery_direction.py)

**The signed excess-charge center crosses to the inward side of its matched control and keeps moving inward at the next reading.** This is the same mixed traveling preparation as before. The result concerns three successive transfers in one history. It does not require the χ and Ψ maxima to coincide.

## What the result says

Compare the full charge center with and without the source. Positive means closer to the source in the inward diagonal chart. Set the size of the first outward shift to one unit. The unit is different for each launch. It is a convenient ratio, not a prescribed displacement.

| Reading | Position relative to the matched control |
|---|---|
| 1 | Zero |
| 2 | One unit outward |
| 3 | Between 0.9375 and 0.995 units outward |
| 4 | More than 0.5 units inward |
| 5 | More than 2.5 units inward |

The first inward transfer is small. The next by itself exceeds one and a half times the initial loss. The third exceeds twice the initial loss. Thus reading 4 is the first crossing and reading 5 increases the lead. The numerical bounds in the table are deliberately conservative.

The launch is the archived 9 × 3 × 3 patch with transverse matter, retained axial population and the exact point exterior. Center it at (0,B,−B). The comparison holds for each of 53 independent start offsets and each fixed integer B ≥ 50 at sufficiently weak positive source strength. The source neighborhood may depend on B and the start. The 53 offsets are separate preparations. The diagram of five readings is not a 53-step trajectory.

## The cumulative rule

Let δₙ be the source-minus-control position of the signed excess-charge center, Q its positive source-independent normalization, and Jₙ the source-minus-control inward current moment on layer n. Each J includes all directed face and edge links on the causal support. The native clock step is 1/19. ChargeTurn.window gives

    δₘ₊ₙ − δₘ = (Jₘ₊₁ + … + Jₘ₊ₙ) / (19 Q).

The theorem crosses proves the exact test. At the end of any window the position is inward precisely when the signed sum exceeds −19 Q δₘ. This allows negative contributions and applies to a single preparation. The theorem windowSlope differentiates the entire sum at zero source on any fixed finite window.

Write L = −J₂ > 0 for the initial loss in current units. The previous certificate and the new weighted inequalities give

    L/200 < J₃ < L/16
    2 J₄ > 3 L
    J₅ > 2 L.

The integer checks are on the derivatives of these strict inequalities at zero. All J vanish at zero. Lean transfers the signs to one common sufficiently small positive strength for the finite list. Theorems beats and recovery combine the results without dividing by a vanishing source perturbation. No extrapolation of the first return fraction is used.

## The rule for later readings

The current can slow down. Define the accumulated downward changes after reading 5 by

    D(N) = Σ from k = 0 to N−1 of max(J₅₊ₖ − J₆₊ₖ, 0).

By telescoping, J₅₊ₙ ≥ J₅ − D(n). The theorem protectedWindow shows that D(N) ≤ 2 L suffices for every one of the next N transfers to remain inward. Conversely a stall or reversal in that interval requires more than 2 L in cumulative downward changes. This condition is sufficient and may be conservative because it discards increases. The proof does not establish that bound for all later windows. An all-time claim would need control at the same source strength, not a different neighborhood for every N.

## Why Newton alone cannot prove this

The Newton companion uses an off-probe clock and signed charge. Its newer After.persistence result treats a two-site release in a large-amplitude regime. That regime cannot be substituted for this fixed mixed wave. The [existing clock proof](Companion/ChargeClock.lean) gives a common positive tick through reading 5 for a detector outside the fourth expansion, for example (10,B,−B). Dividing the increments by that common positive interval preserves their signs. These are relative displacements in lattice labels. A charge center includes charge in the outgoing tails. Sustained transport of a localized physical electron, a calibrated gravitational acceleration and the light-deflection coefficient remain open.

## How to check it

The [external checker](check_recovery.py) composes the four finite current expressions directly from the two archived input layers. It uses v40.5, both generated regulator components, the full area coupling, the direct regulator spring and the sixth-power density well. It differentiates at zero source by propagating complex linear coefficients backward from the four current sums. It never selects a finite source strength, fits a force or runs a trajectory simulation.

Mirror symmetry folds each kernel difference into the inward half. Each coefficient acts on a complex increment dz through Re(c dz). The two orientations of a link account for the factor of two in the current derivative. The omitted reflected half cancels the factor of two from antisymmetric inputs. The previous harmonic checker proposes multipliers on a radius-48 cube and checks the integer residual over its full boundary using the point-kernel equation and strict mirror ordering. The pole lies outside. Only the verified inequalities enter the sign argument.

Lean checks the field-to-current identities from earlier modules, the combined derivative, the conditional crossing and recovery statements, and the general later-window bound. The root and finite coefficient inequalities are external interval proofs. The earlier two full coefficient arrays were compared with the saved forward derivatives at all 53 starts. At offset zero a second checker uses a nonsymmetric direction, the forward product rule and every directed link, and rejects reversed recovery inequalities.

Use the [Metric archive and inverse](METRIC_TRANSFER.md) and the existing pinned Lensing environment. Run `python -B check_recovery.py <archive>`, `python -B check_recovery_direction.py <archive>`, `python -X utf8 verify.py --old`, `python -X utf8 check_pins.py`. The optional per-offset comparison uses the earlier .lake/turn-bounds files. The sign checks themselves do not need that cache.
