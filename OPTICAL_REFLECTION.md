# Which part of the light signal can turn?

**The first-order turn depends only on the difference between the forces on opposite sides of the beam.** The four-plane reading also needs a particular correlation with the original light. Even a large difference need not produce an inward turn. The coefficient is still open.

[Checked derivation](LightDeflection/OpticalReflection.lean) · [Matter calculation](PAIR_REFLECTION.md)

## A cancellation over the entire recorded window

For each populated shot, let f denote the measured complex component χ[0] with the source off. Let G be the derivative at zero source strength of the actual acceleration increment. This includes the on-site term, the directed χ–Ψ area force and the χ spring, all with the native squared time step. Reflect the site i about the launch center to get i′. The surviving variation is

    g(n,i) = Σ_{m=0}^{n−2} Σ_{k=0}^m [G(k,i) − G(k,i′)]/2.

Empty sums are zero. Both measured launch layers have zero source derivative by Joint.sameSeed. Other components can vary at launch and enter G through the evolved fields. No background fields are held constant during propagation.

Each crossing bond between i and j has two time diagonals. On a pair of layers n and n+1 write Δ₊f = f(n+1,j) − f(n,i) and Δ₋f = f(n,j) − f(n+1,i). Use the same definitions for g. The slope contributed by the two diagonals is

    [Re(Δ₊f conj(Δ₊g)) − Re(Δ₋f conj(Δ₋g))]/2.

The centered step counts two consecutive layer pairs. Sum the expression with the original C19 weights and signed arm. The control is even under reflection and the arm changes sign. The even part of the variation therefore cancels in the full plane sum. The control moment vanishes, so differentiating the normalizing denominator contributes zero. Divide at each plane by its own positive signed control flux, difference the two planes on each side, divide by their separations, then subtract the outgoing direction from the incoming one and multiply by the impact label. This is exactly Passage.beam. Returns inside the record contribute with their signs.

OpticalReflection.comparison places this result next to the normalized matter current at both endpoints. The matter probe has its own launch. Its moving control can be asymmetric. Identifying the two remaining correlations would require an additional dynamical argument.

## A quantitative way to exclude a proposed value

Form a nonnegative sum B(u) using the same four planes. Replace the diagonal term by (|Δ₊u|² + |Δ₋u|²)/2, use absolute weights and add the plane and span contributions. These sums measure the sizes of field differences with the actual receiver normalizations. They are not conserved energies.

    P = B(f) B(g)
    2 (conversion × optical response)² ≤ P.

The inequality follows from completing squares and applying PairReflection.squarePrice to the full sum. Suppose the converted matter response tends to K > 0 and the converted light-minus-c-times-matter response tends to zero. Then P must eventually exceed every d < 2 c² K². In particular, if P ≤ (32 − ε) K² recurs for some fixed ε > 0, four is impossible for that family. The number 32 comes from testing four in this inequality.

**The hypothesis of excludesFour is unproved for the physical family.** Transport.fieldBound controls undifferentiated fields. Passage.limitReading assumes a positive limiting flux. Neither bounds the accumulated reflected force derivative below that threshold. A large P gives no sign or lower bound for the turn. A physical conclusion still requires the independent slow-body calibration, escaping-light interpretation and ordered limits. No simulations or changes to the calculation.

## Verification

Local 330cf96f23d1d8394564776c45533498a5e6c3d8 plus working tree. Reused Stage1 evolution, Carrier.kickSplit, Joint.sameSeed, the ForceTangent recurrence argument, squareCurrent, squaredResponse, packetMirror, parityZero, PairReflection.expandMirror, comparison and squarePrice, and Passage.exactReading and opticalLaw. Local and refreshed public discovery found no applicable uniform estimate. The owner audit passed on 574 modules including 31 new theorems. The 15 dependency pins passed separately.
