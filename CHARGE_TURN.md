# Does the traveling preparation turn inward?

[Core split](CORE_SPLIT.md) · [Charge proof](LightDeflection/ChargeTurn.lean) · [Newton clock comparison](Companion/ChargeClock.lean)

**The signed excess-charge center takes one inward step after its first outward step. It remains outside the matched control.** This result uses the same finite mixed launch, without requiring the peaks of Ψ and χ to coincide. It leaves sustained translation of a localized electron open.

## What the new Newton result supplies

LeanNewton's companion establishes an inward first acceleration and an inverse-square limit for separate two-site releases. Its limit varies the starting radius. It does not let a single body travel from one radius to the next. The local companion imports Newton's release and clock theorems directly. The first response of the mixed launch is outward at the same weak source strengths for which the Newton release responds inward. Therefore the two-site sign cannot simply be assigned to the traveling wave.

Retain the Newton measurement. Count the entire excess matter charge relative to the populated history, including any charge that escapes the core. Measure position along the inward diagonal. Compare each reading to its own source-free control. The Newton detector one site from the origin of the patch would lie inside it. Use an outside detector instead. For example, (8,B,−B) is beyond two expansions of a patch with |x| ≤ 4. The finite support theorem and Newton's clock readout give the same positive interval on all three readings of the perturbed history. Each clock interval is the native step 1/19 times the local reference regulator radius divided by χref. Normalizing by it leaves the signs and the fraction recovered unchanged. This is a clock-normalized difference of positions in lattice labels. The earlier optical measurement and physical ruler requirements still apply.

## One history, two signs

Let Xₙ(s) be the signed excess-charge center with source strength s and δₙ = Xₙ(s) − Xₙ(0). Let Q be the positive initial excess charge. Its value is source independent. Fₙ is the full inward signed current moment at layer n, summed over the causal region. ΔFₙ = Fₙ(s) − Fₙ(0). The existing continuity law gives

    δ₁ = 0
    δₙ₊₁ − δₙ = ΔFₙ₊₁ / (19 Q)
    δₘ₊ₙ − δₘ = Σₖ₌₁…ₙ ΔFₘ₊ₖ / (19 Q).

The charge is a two-layer quantity. The current identity evaluates the increment using W = χ × Ψ on the intervening layer. It includes the newly generated transverse χ and the axial matter response. The proof uses both orientations of each face and edge link. It does not identify a shift of the matter intensity with a transfer of charge.

For each of the 53 independent start phases and fixed integer B ≥ 7, the first derivative at zero satisfies

    F′₂ < 0,    F′₃ − F′₂ > 0,    F′₃ + F′₂ < 0.

Thus the velocity changes inward and the cumulative displacement is still outward. These inequalities alone leave the direction of the second step undecided.

For B ≥ 50 a larger harmonic certificate gives two stricter inequalities

    200 F′₃ + F′₂ > 0,    16 F′₃ + F′₂ < 0.

Continuity of the first-order comparison gives, for sufficiently small positive s,

    δ₂ < δ₃ < 0
    1/200 < (δ₃ − δ₂) / (−δ₂) < 1/16.

In plain English, if the first displacement were drawn as 100 units outward, the next one would bring back between 0.5 and 6.25 of those units. These are strict bounds, not an estimate of a physical speed. B is the center offset in (0,B,−B), not a measured physical radius. The allowable strength may depend on the offset and start. The bound does not apply to arbitrary preparations.

## Verification and scope

The [current checker](check_mixed_charge.py) substitutes the two input layers into the coupled field expressions, differentiates the resulting link moment and folds mirror pairs. The [return checker](check_charge_turn.py) uses a sine transform to propose integer multipliers for the off-pole harmonic rows. It then checks the exact signed inequalities on the radius-48 cube and its full boundary using bounded 64-bit integers. A smaller radius-32 witness failed on some starts. A failed witness is inconclusive. The larger domain keeps the pole outside the rows and boundary for B ≥ 50. Changing a witness in the check at offset zero is rejected. There is no simulation, fitted field or assumed equation of motion.

Lean proves the window identity, slope reduction, conditional bounds and clock comparison. The root enclosure and the numerical inequalities on the finite derivative coefficients are external integer interval certificates. The stronger check was run on the 53 saved integer coefficient pairs from the same weights function. No new deployment or dependency pin was introduced.

For a fresh run use the [Metric archive](METRIC_TRANSFER.md). Run `python -B -S check_mixed_charge.py <archive>` then `python -B check_charge_turn.py <archive>` with NumPy and SciPy. Run `python -X utf8 verify.py --old`, `python -X utf8 check_pins.py`. The optional local Newton consumer uses the compiled sibling checkout through LEAN_PATH, outside the main library to avoid a circular dependency. Its source is the working tree on Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e, including the additional Companion and Adjacent files recorded in the research index.

Sustained inward motion would require later signed increments on the same launch to remain inward over the measurement window. To erase the remaining deficit their sum would have to exceed −19 Q δ₃. In addition the excess-charge center must follow the localized body rather than outgoing radiation. Neither condition follows from the Newton release limit or this one return step. The result does not select a gravitational calibration or decide Einstein's coefficient.
