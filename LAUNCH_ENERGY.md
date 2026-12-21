# How much of the signal comes from switching the wave on?

**The sharp boundary stores a finite amount of energy before the light travels.** In the existing populated test, this contribution approaches **10 native transverse carrier energy units per planar cell**. The smooth incident wave’s contribution over the same growing observation interval tends to zero in those units. This makes it essential to distinguish an arriving disturbance from faithful transmission of the incident Maxwell wave.

The number 10 belongs to the unit-amplitude launch and the existing energy definition. It is unrelated to the deflection coefficient. We have no value for that coefficient yet.

## What we compared

Use [the same launch](RECIPROCAL_SIGNAL.md) with zero source strength, refinement index n, pitch e = 1/n and observation length N = 76n. The native update interval remains h = 1/19. A site carries complex vector fields χ and Ψ. The incident side has a rotating transverse χ component of magnitude one. Across the boundary, at depth z > 0, the populated history starts with zero transverse components. Depth means the sum of two site coordinates along the beam's direction. The two receivers sit at depths 2n and 4n.

We use the [exact depth recurrence](LightDeflection/DepthUpdate.lean). This represents each plane with one cell. The [meter proof](LightDeflection/BudgetMeter.lean) shows that for n ≥ 2 the actual finite launch has exactly the same summed central crossings as the planar calculation for depths through 4n. It counts links reaching the detector layer and the longer links skipping over it. The auxiliary upstream region belongs to the planar continuation. Its total is not the total energy of the three-dimensional finite launch.

## Why a dark site can begin with stored energy

The [carrier energy](LightDeflection/CarrierEnergy.lean) includes both motion at a site and energy shared along its links. If a site has amplitudes u and v on the two initial layers, and its neighbor has a and b, the link term before applying its weight is

    (|a − v|² + |b − u|²) / 4.

When one end is dark and the other has amplitude of magnitude one, this is exactly 1/2. The C19 stencil has total weights 8 and 1 to the preceding two depths. At depth 1 both groups cross the boundary. At depth 2 only the longest links cross it.

| Initial location | Stored transverse carrier energy per cell |
| --- | ---: |
| First populated layer | 9/2 exactly |
| Second populated layer | 1/2 exactly |
| Deeper populated layers | 0 exactly |
| Last two incident layers together | Approaches 5 |

[The initial energy calculation](LightDeflection/BudgetSeed.lean) and [edge identities](LightDeflection/BudgetEdge.lean) give these contributions using the original convention for distributing link energy between its endpoints. These are two shares of the same crossing links.

## Follow the energy over all 76n updates

Set the upstream measuring plane at depth −2N−3. [Locality](LightDeflection/BudgetGuard.lean) keeps that plane in the freely evolving Maxwell solution throughout the record. This lets us evaluate what enters the region without guessing what happens inside it. [The exact incoming flow](LightDeflection/BudgetFeed.lean) follows from the pinned Maxwell phase step θ. Write

    C(d) = 2 − 2 cos(e d − θ)
    B(d) = [C(d) + C(−d)] / 4
    F(d) = [C(−d) − C(d)] / 2
    U = (337/2) C(0) + 6 B(0) + 16 B(1) + 2 B(2).

Here d is a depth difference. B is the link energy, F is signed crossing flow and U is the energy of one interior carrier cell. The initial energy up to a receiver at depth z ≥ 3 plus the later input across the upstream plane equals

    A = (2N + 4) U + 10 − 8 B(1) − 2 B(2) + N [8 F(1) + 2 F(2)].

[The wave calculation](LightDeflection/BudgetWave.lean) proves C(d) and its first derivative vanish at zero pitch for fixed d. Consequently n C(d) tends to zero for pitch 1/n. [The refinement proof](LightDeflection/BudgetFade.lean) gives A → 10 and the accumulated incoming crossing term → 0. The individual per-site readings and the duration both vary with refinement. An estimate for one update would not suffice.

## What remains after the fields exchange energy

At the receiver, sum the signed transverse carrier flow over the full observation interval. Call the result P. Let R be the carrier energy remaining upstream of the receiver in the accounting region, and W the signed work supplied to that channel there. The [whole interval balance](LightDeflection/BudgetSum.lean) gives

    P + R − W = A.

The work can have either sign. Since R ≥ 0, an eventual bound P/n ≥ c > 0 would force W/n > c/2 for all sufficiently large n. [This is a necessary condition](LightDeflection/BudgetWork.lean) for such a strong flow. The intensity condition uses a different sum, and its directional test requires positive signed passage. Neither requires that P/n have a positive lower bound.

We also tracked the transverse Ψ kinetic energy and the rest of the disturbed region downstream. Reusing [combined work](LightDeflection/WakeWork.lean) and [the exterior balance](LightDeflection/WakeExterior.lean) cancels the internal receiver crossing. The resulting [two-field bound](LightDeflection/BudgetWhole.lean) is

    final transverse stored energy − net work supplied = A.

For any ε > 0, net withdrawal from this combined account is below 10 + ε at sufficiently fine resolution. This is a bound on signed withdrawal. Large exchanges in both directions can cancel. No upper bound on net supply follows. This account covers carrier energy and transverse Ψ kinetic energy. Other energy terms in the action lie outside its scope.

## What would establish passage?

The [original sign test](LightDeflection/LaterPassage.lean) requires both net and direct flow to be positive. Write O for the [skip and endpoint correction](LightDeflection/CutTrace.lean). The exact test is

    R + max(0, O) − W < A.

A common upper bound strictly below 10 on the left at both receivers would suffice eventually. We have yet to establish that bound, or the separate positive lower bound for the time-integrated two-field intensity divided by n. Bounding every individual exchange by its magnitude loses the cancellations.

## Scope

The preparation, native units and order of limits are unchanged. The clock and ruler of a wave observer still require a reproducible transmitted signal. The upstream flow limit in lattice units does not show that physical light stops or that an observer would see zero brightness. Nor does it identify the fraction of the arriving signal due to the boundary. The nonlinear fields interact, so adding independent wave and boundary solutions would require a separate proof.

This calculation concerns the populated zero-source control. The [joint light and matter comparison](JOINT_RATIO.md) still requires the weak source response, escaping direction, positive slow-body calibration and the large-distance limits. No simulations, fitted coefficients or new dependencies were used. See the [dependency pins](lake-manifest.json).
