# LeanLensingDerivation — Gravitational lensing in C19

**Research paper:** [read the preprint](papers/LeanLensingDerivation.pdf) ([citation and manuscript license](papers/README.md)) | [Zenodo DOI 10.5281/zenodo.25642129](https://doi.org/10.5281/zenodo.25642129).

[Explore the research](https://emergentphysicslab.com/blog/lensing-part-2-does-the-rest-of-the-pulse-bend) · [Support the lab monthly](https://emergentphysicslab.com/sponsor)

[Start with the five V1 theorems and the source map](LEANPOOL.md). G. D. Partin directed this work. AI assistants wrote the Lean proofs.

**[Stage 14i · How much change would erase the inward signal?](SURVIVING_BOUNDS.md)** We compare the two-plane pulse with the identical launch at zero source strength. A joint change of force and displacement is too small to reverse the initial inward reading on its own at any fixed cutoff for sufficiently weak sources. Terms involving one changed factor can still compete with the initial signal. We derive a lower bound on the change required for reversal and a sufficient all-time test. The uniform estimates and the final direction of this pulse remain open.

**[Stage 14h · Does the inward signal last?](ACCUMULATION.md)** Part of the changing χ and Ψ interaction cancels when the measured fields fade. The remaining changes and boundary transfers determine whether the early inward reading persists. The exact test now covers the six-site detector and, separately, any region containing the full disturbance at a finite time. The long-time sign for the actual pulse remains open. [V1 proof guide](LEANPOOL.md)

**[Stage 14g · What cancels when the pulse leaves?](DEPARTURE.md)** separates temporary energy storage from directional transfer. The straight arrivals load the source side more unevenly than the slanted arrivals, even though their sideways current is zero. The exact balance leaves boundary transfer and changing field coefficients to evaluate. Local clearance and the final sign remain open for the actual two-plane pulse.

**[Stage 14f · Following the full pulse](PASSAGE.md)** derives the work balance for every observation time. An additional χ term favors the source. Reversing the incident carrier preserves both early readings and this extra term even when the launch stores directional information. The net direction after the pulse passes remains open. The new fixed-strength sign tests state the remaining estimates explicitly.

**[Stage 14e](WAKE.md) finds an inward transfer one update behind the straight leading edge.** For a finite Maxwell preparation with one isolated leading site, lateral offset b ≥ 2 and sufficiently weak positive source, all three pairs of forward-slanting links favor the source side. The detector covers every contributing site on the sampled plane in this window. These component readings are identical for a release with zero initial phase step. The result leaves the direction of the complete light pulse open.

## Separate optical calculation

**The fast mode turns outward and the slow mode turns inward.** The [Maxwell entry and two-mode derivation](LENSING.md) gives an inward energy-weighted mean for a lossless planar join and a full-window detector. The two modes arrive at different times. The [full-flash theorem](LightDeflection/Lensing.lean) covers this specified optical model. The full off-center direction for a localized launch on the evolving lattice remains open.

## A finite pulse on the moving background

[Stage 14 walkthrough](PULSE.md) · [Detector sign test](LightDeflection/Inference.lean) · [Native energy balance](LightDeflection/Surface.lean)

For a finite patch of incoming Maxwell data the first illuminated diagonal arrival carries positive forward work and zero sideways work in the launched component. A symmetric centered observation cancels sideways work at every time. For an offset beam the full response depends on later arrivals. Lean verifies the finite-window derivatives and a conditional error bound for extending the measurement to infinite time.

## The evolving transition

[Maxwell light entering the gravity background](DYNAMIC.md) follows both fields on one freely evolving lattice from a sharp two-layer preparation. The earliest signal reaches every depth, excites transverse matter and weakens exponentially along the leading edge. At large radius the first-order change in the squared transverse matter signal at the second crossing is negative and scales as inverse radius. The local mode fractions at first arrival cannot determine a full-pulse angle.

## The outer-mode calculation

**The outer optical mode bends away from the positive point source at first order on the pinned rotating background.** This rules out an attractive weak lens for this particular optical prescription.

[Proof plan](STAGES.md) · [Combined theorem](LightDeflection.lean) · [Adversarial review](RED_TEAM.md)

## What was calculated

Imagine sending a broad flat wave past the source, along the z direction. At one side of that wave, a little closer to the source, the phase gets ahead. Farther out it lags. A line joining equal phases therefore tilts. The direction perpendicular to that line points slightly outward. This calculation predicts that tilt and compares it with the local direction of energy flow for a single mode.

Measure b > 0 perpendicular to the incoming direction. The source is at b = 0. Positive angle means increasing b. The launch and exit planes are at −L and L. Normalize the distant squared index to one. The outer-mode theorem is `LightDeflection.pointDeflection`.

    dθ/ds at s = 0  =  −2 η μ/b × L/√(b²+L²)
    0.02975 < −2 η < 0.02976

Here s scales the weak source. The fractional reduction of the clock at distance R has derivative μ/R. Both μ and b are positive. The coefficient is dimensionless. It is neither an angle in degrees nor a measured astronomical constant. The distant-endpoint slope is approximately +0.02975 μ/b. The [weak-field GR point lens](https://www.ics.uzh.ch/~jyoo/class/2019/lectures/ch5.pdf#page=1) gives −4 μ/b in this sign convention when the clock coefficient is matched to GM/c². This comparison uses the same clock calibration on both sides. No identification of lattice energy with an SI mass enters the proof.

## Derivation

1. **Start with the measured clock.** [Point](LightDeflection/Point.lean) imports Gravity's free rotating point histories. At epoch n the source has positive native energy derivative 12D/χref at the origin and zero derivative elsewhere. The clock coefficient is μ = (12D/χref)/(4π·12D). The reference χ radius is 15.130466, with nonzero Ψ. This is a prepared population, distinct from the empty radius-19 Maxwell vacuum.
2. **Let both fields respond.** Write x = |χ|²/361 and zₚ = |Ψ|²/361. Outside the source the discrete Green equation eliminates the stencil correction. The common rotation load K then forces zₚ = K/361 − 3(x−1)⁵. When χ decreases, Ψ increases. [Controls](LightDeflection/Controls.lean) checks the local Metric certificate and a mixed eigenvector on this same exterior.
3. **Find the change in speed.** The larger root f of (f−1)(f−x)−zₚf = 0 fixes the local wave cone. Metric uses the clock factor x and spatial factor x/f. A clock dent d changes ambient X into X(1−d)². At fixed frequency the squared index is f(X)/f(X(1−d)²). Its derivative at zero is 2η with η = X f′(X)/f(X). [Response](LightDeflection/Response.lean) differentiates the constrained root. [Bounds](LightDeflection/Bounds.lean) proves the interval by rational inequalities. Holding Ψ fixed would reverse the sign.
4. **Solve the phase equation.** Let R(b,z) = √(b²+z²). At unit incident wave number the stationary phase is z + s U. The linearized squared-gradient equation requires ∂z U = η μ/R. Zero correction at launch fixes the solution uniquely along each b > 0.

       U = η μ [log(R(b,z)+z) − log(R(b,−L)−L)]

   [Phase](LightDeflection/Phase.lean) differentiates both spatial coordinates and recovers Metric's signed heading independently. [Optics](LightDeflection/Optics.lean) checks that the dispersion residual and its strength derivative vanish at zero. Differentiating arctan of transverse over forward wave number gives the exit result above. First differentiate at zero, then send L to infinity. No geodesic equation is imposed.
5. **Check what a detector could see.** [Flux](LightDeflection/Flux.lean) checks Maxwell vacuum flux alignment separately. In the occupied principal model, the quadratic stiffness is u²+(pu−rv)²/361 for transverse amplitudes u,v and background amplitudes r,p. Its two stresses on an eigenmode give flux proportional to the wave vector with factor ω f (u²+v²). [Bundle](LightDeflection/Bundle.lean) proves that positive weighting on one side preserves the sign. It also bounds how much transverse current outside this approximation would be needed for a reversal.
6. **Open problem.** A finite packet can spread or exchange energy between modes. Prove propagation and the detector residual estimates for actual linearized C19 histories under joint refinement. The pointwise optical limit does not supply these estimates. The optical result alone cannot establish the observed deflection of physical light.

## Reproduce

Lean 4.36.0. Run `python verify.py` from this directory. Run `python check_wake.py` for the paired paths and their exact first variations. For the leading edge arithmetic run `python check_dynamic.py`. For the independent two-mode calculation run `python check_lensing.py`. After the build, run `python check_pins.py` to compare the dependency checkouts with the lockfile and `python check_sign.py` for the independent arithmetic check. The verifier builds every proof module, checks module coverage, and checks transitive axiom dependencies. The local cache uses ignored Lake overrides. The tracked manifest pins the Git dependencies. The verifier and audit are adapted from the MIT-licensed Gravity verification scripts.

| Direct owner | Reused result |
| --- | --- |
| [Gravity](https://github.com/gpartin/LeanGravityDerivation/blob/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d/LeanGravityDerivation/Stage2/PointSource.lean) | Free point family, measured energy, clock and continuum limit |
| [Metric](https://github.com/gpartin/LeanMetricDerivation/tree/baecb6ed73140d018e817291b609d29e85c48594/LeanMetric) | Outer characteristic, optical tensor, preparation derivative, path identities |
| [Maxwell](https://github.com/gpartin/LeanMaxwellDerivation/blob/8ba1c40fa36fa88d01a8c658680f2f33d920c64f/LeanMaxwellDerivation/Transport.lean) | Vacuum energy flux check |

The earlier Metric V2 layer calculation informed the question. No unpinned V2 code, dark matter witness, simulation or LeanPool import is required.


## Reviewed LeanPool shared evolution

The unrestricted native two-field time step and its uniqueness proof now import C19Core.Extensions.InfiniteDynamics, using the reviewed consolidation from [LeanPool #1497](https://github.com/LeanPool/lean-pool/pull/1497). Existing physical claims and the original named readout interfaces remain unchanged.
The adapted LeanPool review changes retain their Apache-2.0 license (LICENSE-LeanPool).
