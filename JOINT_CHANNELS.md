# Which terms decide the light-to-matter ratio?

**The calculation gives an exact expansion for matched finite samples. The value four remains open.** Light and matter use the same lateral weights on C19 links. The light record tracks transverse energy over the entire observation. The matter record tracks changes of phase current at the two ends of the measurement. The shared geometry removes symmetric contributions. It does not force the remaining currents to be proportional.

[Lean source](LightDeflection/JointChannels.lean) · [Calibration](RECEIVER_SCALE.md)

## The joint calculation

Use the populated source and its matched control. Let s be native source strength, g the source conversion ds/dσ at zero, n the refinement, d the calibrated length per label and c the coefficient under test. B is the optical impact label, R the matter radius in labels, T the actual control lag and ρ = χref/19. The matter measurement spans m updates and total excess charge Q(s) with Q(0) ≠ 0. The variables here refer to the aligned samples of [SharedRange](LightDeflection/SharedRange.lean).

For each of the 18 directions j form the *signed* combination

    Fⱼ(s,c) = (B/2) [P_out,j(s) − P_in,j(s)]
              − (c/4) R² (T/ρ)² Uⱼ(s) / [19 m Q(0)].

The direction numbers are zero-based Lean indices. C19 weights are already included in P and U. Write S(s) for the corrected optical energy moment below. Then the physical-strength derivative of the finite comparison is

    D(c) = lim(s → 0) g d [S(s) − Y(F(s,c))] / s

    Y(F) = (F₄ − F₂) + (F₃ − F₅) + (F₆ − F₁₀) + (F₁₁ − F₇)
         + (F₈ − F₁₂) + (F₁₃ − F₉) + 2(F₁₅ − F₁₆).

`jointExpansion` holds near zero and `nativeCombined` takes this weak derivative on each fixed record. This preserves the full source and ruler factor. The calculation takes the derivative of the combined sums, avoiding an extra smoothness assumption on every probe component.

## What cancels

* **Initial light energy.** The transverse χ samples agree with their controls on both starting layers. Their initial energy and initial two-layer link boundary contributions cancel exactly. The axial fields are allowed to change.
* **Interior times and axial background current.** The existing charge-center balance leaves endpoint velocities. The reference has zero exterior area and hence zero matter current. The same enclosing region covers both endpoints. No flux at a smaller moving core boundary has been assumed zero.
* **Changes proportional to total charge.** The corrected current subtracts Q(s)/Q(0) times the control current. This removes a rescaling of the control while retaining the effect of any redistribution.
* **Symmetric directional changes.** Directions 0, 1, 14 and 17 carry zero lateral weight. Each of the other pairs enters by subtraction, so any part equal on both partners disappears before taking absolute values. This applies to the directional sum only. The fields on those four directions still affect the dynamics and energy moment.

## What survives

**Light.** P is the source-on minus control transfer summed over a strip for a given direction, divided by the control exit flow times strip width. `beamChange` expands it using [the existing link identity](LightDeflection/JointLight.lean). Over each link the transfer retains the field paired with the neighboring two-step change and the terminal two-layer boundary term. Setting the auxiliary split frequency to zero here is an algebraic identity for every history.

**Matter.** Let W = χ × Ψ. At each endpoint sum the C19-weighted imaginary part of conj(Wᵢ) · Wᵢ₊ⱼ over the full envelope covering the probe at both endpoints. Write Δ for the final minus initial endpoint sum. Then Uⱼ(s) = Δⱼ(s) − Q(s)Δⱼ(0)/Q(0). The factor −1/19 comes from multiplying the matter-current factor −1/361 by the time conversion 19. The 1/4 comes from the squared calibration of the diagonal ruler.

**Optical energy moment.** In each strip take the change in final transverse energy minus the change in work exchanged with the other fields. Weight it by the lateral arm. Subtract the source-on entrance center times the sum of the source-on final energy minus initial energy minus work. Divide by the same strip normalization as P. S is B times the outgoing result minus B times the incoming result. `centerCorrection` keeps the moving center even if the two strips lose different amounts of energy.

## Decision

At c = 4 the ruler factor cancels algebraically. The surviving test is whether the *weighted* difference between the energy moment and the seven signed pairs vanishes in the physical limits. Neither term must vanish separately. The two currents come from distinct preparations, so equal weights alone do not cancel them.

`ratioError` gives a quantitative check. If the scaled matter response is at least k > 0 and the absolute combined difference quotient is at most E near zero, the finite ratio differs from c by at most E/k. The proof does not supply E → 0 or establish k for the physical family.

The combined remainder and the independent calibration of positive K remain open. The moving localized core and escaping direction can differ from the finite strip and charge-center readings. A finite matched sample assumes positive control crossings and an aligned chart.

## Provenance and verification

Preflight continued V405-LENSING-DIRECT-ORDER-20261219 on 330cf96f23d1d8394564776c45533498a5e6c3d8 plus the local working tree. The pinned Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, Metric baecb6ed73140d018e817291b609d29e85c48594, Maxwell 8ba1c40fa36fa88d01a8c658680f2f33d920c64f, Gauge f6de20bd2b62e6c4960f279b0f2e3745242ec32e and Core 256162ba4119650411258c4776638458ad21a481 remain unchanged. Local and refreshed public discovery informed the comparison. Gauge's bond rotation identifies a current and Lorentz's pitch reversal concerns a specified branch. Neither supplies proportionality on the populated preparations. The calculation reuses Joint.stripWork, nativeResponse, bodyReadExact, matchMean, probeStep, Matter.bodyVelocity, flowArea, Dynamic.armStep, Links.sideFlip, acrossEq and Ranging.reducedMass.

The single-worker incremental owner audit checked 566 modules including 27 new theorems. The 15 dependency pins passed separate checks.
