# Stage 14f · Does the inward transfer survive?

**The complete pulse direction remains open.** Part of the next reading is provably inward, and its size is known. It is already determined by two adjacent field layers. The rest of that reading and all later ones can have either sign in the balance. No sign for their actual sum has been proved.

We use the same freely evolving history, the same empty-patch control and the same component-0 bond current as [Stage 14](PULSE.md). The fixed detector is the [six-site screen](WAKE.md) immediately behind the first diagonal tip. Later it can miss work elsewhere on that plane. The result about complete coverage in the first two updates ends there.

## 1. Check what the launch preserves

Take the incoming Maxwell wave and invert its spatial coordinates about the launch plane's center, leaving time unchanged. [Orientation](LightDeflection/Orientation.lean) proves the inverted wave obeys the free equations. For sufficiently small positive wave number, the original and inverted plane waves carry opposite forward currents.

The carrier phase at a site depends on its plane number D = i₁ + i₂. On the cut D = c, inversion leaves that phase unchanged. If the launch patch samples **only this plane**, it records identical data from the two waves. The gravity side is identical as well. The *entire released histories coincide* at every site and time, for every source strength. No later observation of those histories can recover which incident direction supplied the samples. This includes the single-site example.

[TwoPlanes](LightDeflection/TwoPlanes.lean) gives a minimal directional control. Illuminate j and j + (0,−1,−1). They are adjacent along the fastest link, two plane numbers apart. This retains the isolation gap and reflection symmetry from Stage 14e. The direct χ term across this bond, computed only from layers 0 and 1, is

    +a² sin(δ) sin(2e)    for the original carrier
    −a² sin(δ) sin(2e)    for the reversed carrier.

Here a is the transverse amplitude, δ the phase step per update and e the phase scale per plane. The signs are strict for 0 < δ < π and 0 < 2e < π. This is a test of the initial data, not a claim about the net current after release.

[Matched](LightDeflection/Matched.lean) proves a stronger control. Even with different initial directional data, the first two screen readings summed over time and the additional lateral term below are identical under reversal. This holds for every isolated tip, including both examples. Thus the early sign alone cannot identify a response specific to the incident direction. An even response under reversal can still be a genuine source effect.

## 2. Track every time interval

Let χᵢ(n) be component 0 at site i on layer n. Write ⟨x,y⟩ for the real part of x times the complex conjugate of y. On the bond from l to i with stencil weight w define

    H(n) = (w/2) [⟨χₗ(n),χᵢ(n+1)⟩ − ⟨χᵢ(n),χₗ(n+1)⟩].

The original current uses the change between n and n+2. Expanding it gives the exact identity in [Flow](LightDeflection/Flow.lean)

    J(n) = H(n) + H(n+1) + M(n).

M retains all terms involving the coupled area W = χ ∧ Ψ in the bond current. Both fields inside H still undergo the full nonlinear evolution. H and M are algebraic parts of a measured current, not individually conserved energies. H occurs in two successive updates because of how the centered change is defined. Its second occurrence is not a second independent observation of bending.

Project onto the forward or sideways axis and sum over the screen. Use H and M for these projected sums too. Let U(N) be the detector's total over updates 0 through N−1. For every N ≥ 0,

    C = U(2) + H(2)
    R(n) = M(n+2) + 2 H(n+3)
    U(N+2) = C + Σ_{n=0}^{N−1} R(n) − H(N+2).

The last subtraction keeps the last time pair from being counted twice. At N=0 it cancels H(2) exactly. At N=1 the change from U(2) is H(2) + M(2) + H(3). We have proved the sign of the first of these three terms. C alone is not the three-update reading.

## 3. Determine the already fixed transfer

Use the same isolated leading site j, lateral offset b = j₁−j₂ ≥ 2 and sufficiently weak positive strength s as in Stage 14e. On each slanted route from m = j + (0,1,1) to i = m+d, let h = j+d be the alternative intermediate site. Let p, u, v denote the axial Ψ of the gravity background on layer 2 at i, m and h respectively. [Carry](LightDeflection/Carry.lean) reuses the two-path update. The link's H(2) is a positive amplitude and weight factor times

    2 + (⟨p,u⟩ + ⟨p,v⟩)/361.

For an outer link minus its inward partner, the derivative of this expression at zero source strength is

    (χref L / 361) [2 ΔG(i) + ΔG(h)] < 0.

χref is the positive background χ radius, L the positive radial slope used in Stage 14e and ΔG the outward minus inward difference of the exact point-source kernel. The term at m cancels. Both differences are strictly negative by the existing lattice reflection proof. [Echo](LightDeflection/Echo.lean) includes every bond on the screen and proves the strict lateral sign at positive weak strength. The straight contribution has zero lateral projection.

Consequently the positive amount of opposing transfer needed from the **remaining terms R** exceeds the magnitude of the two-update inward reading. In symbols, 0 < −U_side(2) < −C_side. This compares fixed-strength readings. The Stage 14e derivative margin uses different units.

## 4. Take the complete pulse limit

[Pass](LightDeflection/Pass.lean) and [Survival](LightDeflection/Survival.lean) give two ways to settle the sign at a fixed source strength.

* **Signed sums.** When H tends to zero on both axes and the chronological sums of R converge to A_side and A_forward, the limiting observation is inward with positive forward total exactly when

      A_side < −C_side      and      A_forward > −C_forward.

  This allows cancellations. No interchange between infinite time and source differentiation is needed. Equality on the sideways threshold gives zero net sideways transfer. Equality on the forward threshold leaves the direction ratio undefined as a measurement.

* **Bounds from the local fields.** [FieldBound](LightDeflection/FieldBound.lean) replaces each real inner product by half the sum of squared magnitudes of its inputs, retains both bond endpoints and uses absolute projection weights. The cost B(n) covers the mixed force and field changes in M(n+2) and twice the direct pair in H(n+3). It bounds |R(n)| and |H(n+3)|. If Σ B(n) is finite, the boundary term vanishes and the detector converges. [Certificate](LightDeflection/Certificate.lean) proves

      |U(∞) − [U(N+2) + H(N+2)]| ≤ Σ_{n≥N} B(n).

  Under this finiteness hypothesis on both axes, a strictly inward limit with positive forward total is equivalent to some cutoff where the corrected readings beat the respective remaining bounds. The ratio then converges and all sufficiently long observations have that sign. This does not require every individual late update to favor the source.

For the matched original and reversed launches the known lateral C cancels. Under the square bounds, the difference of their full lateral readings equals the sum of the differences of R alone. This is a comparison of signed readings, not of normalized angles.

## What still prevents a full verdict

Neither the convergence estimates nor the required net sign have been established for the actual two-plane release. Finite spatial support at each time gives no bound on how often a fixed site is revisited. The moving-front estimate samples different sites. The native volume balance retains local field work and changes of stored potential. It cannot simply be converted to a bound on the time integral of the detector fields.

[Stage 14g](DEPARTURE.md) derives signed cancellations for the two-plane pair and isolates the remaining boundary and field-change contributions. Decay at the fixed detector is still open. The exact signed test remains usable even if the absolute square costs are too large. Separate work is needed to pass from a fixed six-site, single-component measurement to the full outgoing radiation over a growing aperture. No observational prediction or priority claim follows from this calculation.

Run `python verify.py` and `python check_pins.py` from the project directory. All derivations here are algebraic or analytic. No field simulations enter the calculation.
