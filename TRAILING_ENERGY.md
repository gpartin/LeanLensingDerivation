# Does the trailing energy keep an inward direction?

**The trailing region always retains a share of the measured energy. Whether its inward imbalance lasts is open.** The earlier [inward shift at update 2](WEAK_ONSET.md) occurs at the leading edge. This calculation tests the rest of the advancing pulse at fixed source strength. It gives a necessary and sufficient condition for a sustained positive slope and an independent way to rule it out.

Imagine following the beam with a ruler. A shift of one lattice spacing looks smaller and smaller compared with the distance traveled. To maintain a positive slope, an excess on the inward side must show up at distances from the original axis that grow with travel time. The two sides could differ strongly and still cancel in the sum. We can now specify which part of the difference must survive, where and by how much.

## Measurement and scope

Use the native v40.5 two-site preparation, centered update with step 1/19 and the launched transverse χ component. The example has launch depth −2 and positive lateral offset +2. Positive lateral moment below means toward the source for that orientation. We retain the entire transverse width. The measured energy is the positive time-pair carrier energy. It can exchange energy with the other fields. The measured slope is a ratio of energy moments. Identifying it with an outgoing Maxwell direction requires additional work.

Let j be the launch tip, s the fixed source strength and n the update number. X is forward displacement from j and Y is inward displacement from the incident axis. Choose a moving depth cut with forward displacement pₙ. For the final theorem assume pₙ/n tends to a speed v strictly between 0 and 2, in lattice depth units per update. This includes a family of observers. No particular speed has been selected as physical. For sufficiently large n the cut is ahead of launch and at least two depth units behind the tip.

* F covers X ≥ pₙ. T covers pₙ ≤ X < 2n. The leading region covers X ≥ 2n.
* E denotes energy summed over T, and E_F the sum over F. Let X_T and Y_T denote the sums of X and Y weighted by energy in T. Use the same convention for F.
* A sustained inward slope means some fixed b > 0 satisfies Y_F / X_F ≥ b at every sufficiently late update. This allows oscillation above b. It implies neither convergence nor monotonic change.

## 1. Can all the energy be hiding at the tip?

[GateStorage](LightDeflection/GateStorage.lean) reverses the links that cross the tip cut. Each link contributes at both endpoints under the existing energy convention. Its trailing endpoint is at most two depth units behind the cut. [CrestStorage](LightDeflection/CrestStorage.lean) uses finite propagation and the earlier amplitude bound. At n ≥ 1 the older time layer vanishes at and beyond the tip. Only the nose can have nonzero field there on the newer layer.

    E_F − E = G + 176 P
    0 ≤ G ≤ E,    P ≤ E,    P ≤ 400⁻ⁿ for weak sources.

G counts the tip side of the links across the cut. P is the squared magnitude of the newer nose amplitude. The coefficient 176 includes the time difference and the link terms internal to the leading region. A three-square inequality at the neighboring sites bounds P by the energy immediately behind the cut. Thus [TrailingMass](LightDeflection/TrailingMass.lean) proves

    E_F ≤ 178 E
    E_F ≤ 2 E + 176 / 400ⁿ    for weak sources.

The first bound gives a fraction even if both energies decay. The second is an absolute error bound. If E_F has a positive lower bound at late times, the trailing fraction has lower limit at least one half. Neither bound supplies that lower bound on E_F. Both measurements include storage on shared links, so a surviving fraction need not represent a separate freely traveling pulse.

## 2. Does removing the tip change the verdict?

For the weak background, 0 < X_T ≤ X_F ≤ 532 X_T once the cut satisfies the conditions above. The earlier [tip estimate](LightDeflection/TrailingBulk.lean) bounds |Y_F − Y_T| / X_F by 1/n. Together these prove [ownIff](LightDeflection/OwnDirection.lean). A sustained positive floor for Y_F / X_F exists exactly when one exists for Y_T / X_T. The slopes may have different values. The constants 178 and 532 are conservative bounds.

## 3. Which force terms decide the sign?

Reflect sites across the incident axis. At each site let e be the average of the carrier and its reflected copy. Let o be half their difference. The launch has o₀ = o₁ = 0. Reuse [oddHistory](LightDeflection/PairForce.lean) for the native update. With aₖ the half-difference of the complete increments at step k, including the time step squared, spring, on-site and coupled χ–Ψ terms,

    oₘ = Σ_{q=0}^{m−2} Σ_{k=0}^q aₖ.

For a field f let Q(f) be its carrier energy at one site and time pair. It sums squares of the time difference and the crossed differences with neighbors. B(e,o) replaces each square by the real inner product of the corresponding two differences, keeping its weight. [ParityEnergy](LightDeflection/ParityEnergy.lean) expands the squares. The energies at mirror sites differ by 4 B(e,o). Summing both sides once gives the exact [force formula](LightDeflection/TailForces.lean)

    E   = Σ_T [Q(e) + Q(o)]
    Y_T = Σ_T Y · 2 B(e,o).

The sums use a mirror-symmetric support enlarged by zero-energy sites. The cross term is signed. Its value depends on how the differences line up with the common wave. Large difference energy alone cannot identify a direction. These equalities hold at the actual strength s. No expansion around s = 0 or exchange of limits is needed.

## 4. A necessary and sufficient test at late times

Choose c > 0 and set r = c(n+5). The five extra layers come from the existing symmetric support bound. Retain only sites of T with |Y| ≥ r, called the wings. In the double sum for o retain only increments satisfying

    2(k+2) ≥ pₙ + r.

Call the resulting field o_late. [ForceWindow](LightDeflection/ForceWindow.lean) uses the causal width bound with one neighbor step to prove identical energy and overlap there. This discards early entries of the local sum exactly. Later increments still depend on earlier fields. It does not require the external source to keep accelerating the beam.

Let Sₙ(c) be the wing sum of Y · 2 B(e,o_late). [TailWings](LightDeflection/TailWings.lean) and [LateResponse](LightDeflection/LateResponse.lean) give

    |Y_T − Sₙ(c)| ≤ r E
    pₙ E ≤ X_T ≤ 2(n+5) E.

The central part can contribute at most its width times all the energy. If Y_T / X_T stays above b > 0 and pₙ ≥ u(n+5) eventually, choose c = bu/3. Conversely Sₙ(c) ≥ 2r E guarantees Y_T / X_T ≥ c/2.

**[weakPersistence](LightDeflection/TailPersistence.lean)** For each admissible cut, for all sufficiently weak fixed sources, the full slope has a sustained positive floor exactly when there exists c > 0 with

    Sₙ(c) ≥ 2c(n+5) E    at every sufficiently late n.

If that holds, completing the square also requires

    Σ_wings Q(o_late) / E ≥ (c/2)².

This second test only measures size. If the fraction tends to zero for every c > 0, sustained inward slope is impossible. The proof permits the threshold and starting time to depend on s. It gives no source-independent lower bound.

## Remaining decision

For the actual positive weak source, establish the signed wing inequality or prove it fails arbitrarily late for each c. A productive next calculation is to project the accumulated force differences onto the common wave on those moving wings, retaining the sign of the complex products. A bound on the absolute force at the launch cannot decide that question. Separately, establish surviving forward energy, convergence, cutoff stability and identification with outgoing light before claiming a physical deflection. See [V2](V2.md). No simulations, detector enclosures or assumed ray equations enter these proofs.
