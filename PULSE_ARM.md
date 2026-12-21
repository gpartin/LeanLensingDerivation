# What the populated light pulse must retain

20 December 2026 · [Lean proof](LightDeflection/PulseArm.lean) · [Previous distance estimate](PULSE_DISTANCE.md)

The static source field is stronger on the near side of the beam. A detector measures the change in the direction of transmitted energy. Its response to a change at a particular site can have either sign. This calculation shows how much of that response can contribute to a turn after exact symmetries are taken into account.

**What changed.** The earlier estimate needed a bound on total weighted sensitivity to conclude that a shrinking lateral moment kills the inverse-distance signal. This proof removes that hypothesis. It also pairs sites at opposite longitudinal positions before bounding the response. A large response at one site can be entirely canceled by the other.

## A bound across the centerline

Take the same v40.5 / V3.7 populated tandem history, native complex χ and Ψ, directed C19 area and χ spring, centered step 1/19. Use the four signed detector readings from the matched control, including returns and separate denominators. The coefficient at each site comes from differentiating that evolution at zero source strength. The observation length is arbitrary and finite. No simulation, ray trajectory, imposed index of refraction or fitted coefficient enters.

Write B for the positive lateral label of the beam. For a site i on the source side, let yᵢ be its lateral label, dᵢ = B − yᵢ its distance in labels to the centerline and Rᵢ = 1 + |i| its regularized radius from the source. The reflected site is i*. G is the C19 Green function. There is one constant C > 0 independent of the history length, detectors, B and i such that

    0 < G(i) − G(i*) ≤ C dᵢ / [Rᵢ (B + Rᵢ)].

This is an upper bound. Its constant has no role as a prediction for the deflection coefficient. For fixed dᵢ with Rᵢ comparable to B, the difference is at most of order 1/B², even one label off the centerline.

The proof uses the exact discrete field equation. Away from the pole the mirrored difference is a weighted average of neighboring values. Close to the centerline, compare it inside a lattice ball of radius Rᵢ/8 with a multiple of

    P(x) = |x − i|² + 2 + 2 dₓ (Rᵢ − dₓ).

The normalized positive-sign Laplacian of P is exactly 2. A positive interior maximum of the excess over the comparison would contradict that calculation. The inverse-radius estimate controls the edge of the ball. A link jumping over the centerline goes straight to its mirror. At such a pair the field difference changes sign and the two comparison values have nonnegative sum. This treats all 18 links. Farther from the centerline and near the pole, the original global inverse-radius estimate suffices. See `shieldLaw`, `comparison`, `gradient` and `sharp`.

## What survives in the signed measurement

Let cᵢ be the full signed four-plane response coefficient from [PulseDistance](LightDeflection/PulseDistance.lean), wᵢ = cᵢ/Rᵢ and X the impact label times the weak inward turn. The theorem `fullWidth` proves

    |X| ≤ C W,     W = Σᵢ |1 − yᵢ/B| |wᵢ|.

The sum for W is over the full finite input domain. Thus W → 0 implies X → 0, even if Σᵢ |wᵢ| grows without bound. W describes sensitivity to background changes. It cannot be inferred from an intensity image of the pulse.

We can do better for the inward sign. Keep only the source side as in the earlier exact expansion. Extend w by zero elsewhere and reflect sites through the source's zero-depth plane. Call that reflection T. It exchanges depth z with −z while keeping the lateral label fixed. On the union of the retained domain and its reflection, define

    aᵢ = (wᵢ + w_{T i}) / 2
    Hᵢ = Rᵢ [G(i) − G(i*)]
    Fᵢ = dᵢ / (B + Rᵢ).

The source factor H is unchanged by T. The detector response need not be. Counting both members with the average includes each original contribution once, including sites on the plane. The theorem `response` gives the exact equality and `inwardBound` gives the one-sided estimate

    X = Σᵢ Hᵢ aᵢ   ≤   C Σᵢ Fᵢ max(aᵢ, 0).

Only the part that survives addition at opposite depths can contribute. These are pairs of input sites in one derivative of the entire detector record. They are not pairs of arrival times. Discarding negative terms gives an upper bound only.

## Implication for four

The theorem `fourRequires` uses the same aligned family and smooth matter readings as [Passage.calibration](LightDeflection/PassageRules.lean). If the independent mean matter impulse tends to A > 0 and the measured optical-to-material ratio tends to four, then X tends to A. Consequently the sum Σᵢ Fᵢ max(aᵢ, 0) must eventually exceed a fixed positive number. If it tends to zero, those hypotheses are incompatible on any nontrivial limit family.

**Unresolved.** We have no lower bound of that kind for the actual evolving detector coefficients. Even a positive lower bound on that sum alone would leave the negative part to account for. The decisive quantity is the signed sum Σᵢ Hᵢ aᵢ on escaping records, compared with the independently calibrated matter average. No positive limit, sustained turn, physical family or value of four has been proved or excluded for the launch.

Local working tree on LeanLensingDerivation 284352eb7b57443b422104886e9e9c8839aa8028. Reused the [Green equation](LightDeflection/GreenOrder.lean), [depth reflection](LightDeflection/PulseGradient.lean) and Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d kernel and inverse-distance estimate. C19Core 256162ba4119650411258c4776638458ad21a481 unchanged. Discovery covered 24 local checkouts and a refreshed public inventory of 21 repositories. The Newton diagonal estimate uses a different geometry. No dependency.
