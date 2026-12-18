# Stage 14p · What the third update does

## Result

The third reading can be computed from χ and Ψ on layers 2 and 3. The direct χ interaction across each pair of mirrored receivers contributes **outward**. Together those three contributions are less than one thousandth of the earlier direct χ advantage. The proof leaves the remaining contributions unbounded, so the sign of the full third reading is still open.

The [Stage 14o](LINK_TRANSFERS.md) preparation and sign convention carry over. There are three pairs of fixed receivers, with the inner receiver of each pair closer to the source. Positive signed readings are outward. The first nonzero sideways difference in the accumulated component-0 reading is inward. Let X be its positive magnitude and Y the positive magnitude of its direct χ part. For the [V1 launch](LEANPOOL.md) at lateral offset at least two, with a sufficiently weak positive point source,

    reading after two updates = −X
    0.55 X < Y < 0.95 X

The eight local proof modules below use the namespace `LightDeflection.Dynamic.Links`. The identities apply to freely evolving histories. The strict size and sign estimates use the prepared launch assumptions. The final persistence test needs additional hypotheses.

## 1. Eliminate the unknown next layer

Write a for the older field layer and x for the newer one. For the third update these are layers 2 and 3. The tick duration is 1/19. For either field u, write Fᵤ for the corresponding coupled acceleration at x. The centered change across the update is

    δu(i) = 2 [uₓ(i) − uₐ(i)] + Fᵤ(x,i) / 361

This follows by subtracting the older value from the original second-order update. It retains the on-site force, the spatial coupling and the nonlinear restoring term. [ThirdDrive](LightDeflection/ThirdDrive.lean) reuses the native `forced`, `Screen.push` and `splitLink` proofs. No approximation to the field evolution is needed.

For neighboring sites i and k let w be their link weight. Use component 0 unless a vector is specified. Write ⟨a,b⟩ for the real part of a times the complex conjugate of b. With χ and both accelerations evaluated at x, the change D of the direct half-link H is

    D(i,k) = w [⟨χ(k),Fχ(i)⟩ − ⟨χ(i),Fχ(k)⟩] / 722
    H₃ = H₂ + D

The two terms from doubling the current χ value cancel by symmetry of the real inner product. The old-layer terms give exactly H₂. The mixed work uses W = χ ∧ Ψ, the same vector product as in the governing equations. In the repository's notation, adj is the conjugate action entering those equations. Take component 0 after applying adj.

    A(i,k) = ⟨−adj(Ψ(i), W(k)) / 361, δχ(i)⟩
           + ⟨ adj(χ(i), W(k)) / 361, δΨ(i)⟩
    M(i,k) = w [A(i,k) − A(k,i)] / 2
    third link reading = 2 H₂ + D + M

This evaluates the entire old remainder H₃ + M as H₂ + D + M. It also applies separately to each of the 42 signed comparisons. The two copies of H₂ arise from the centered current and the recurrence. They do not represent energy creation.

## 2. A small outward contribution

[ReceiverPower](LightDeflection/ReceiverPower.lean) strengthens the earlier comparison of phase-aligned χ. Divide the transverse χ amplitude at the receiver by its common launch and path factor. At zero source strength the result is real. The imaginary part can change with source strength, but the derivative of its square vanishes at zero. The earlier strict derivative comparison therefore also controls the **squared magnitude**. For sufficiently small positive strength, each inner receiver has larger transverse χ squared magnitude than its outer partner.

[BridgeExchange](LightDeflection/BridgeExchange.lean) isolates the term 2w[χ(k) − χ(i)] in the direct stencil force. This leaves the other 17 direct neighbors, all area terms and the on-site force in the residual. Substituting just this link's direct term at both ends gives

    direct exchange part of D(i,k) = w² [|χ(k)|² − |χ(i)|²] / 361

For the link between mirrors, w = 1. The two endpoints each enter the directional screen measurement, with a lateral step of magnitude two. The paired contribution is 4 times the squared-magnitude difference divided by 361. This counts one physical link with the original detector weighting.

[ThirdBridge](LightDeflection/ThirdBridge.lean) proves that each contribution is positive and below 1/1000 of the corresponding direct advantage. Let B be the sum of the three. Then 0 < B < Y/1000. This bound concerns one part of the force on three links. The full current on those same links also contains other forces and mixed work.

## 3. Two different sign tests

Project D and M over the six sites using the original sideways weights. Call the results D₀ and M₀, with index zero denoting the third update. Define R = D₀ + M₀ − B. Every term of R is specified by the two layers above.

    third update alone  = −2Y + B + R
    accumulated reading = −X − 2Y + B + R

[ThirdTest](LightDeflection/ThirdTest.lean) proves the exact sign tests and strict necessary lower bounds for a zero or positive result.

| Question | Exact test for inward | Necessary for zero or outward |
| --- | --- | --- |
| Does the third update add to the inward reading? | R < 2Y − B | R > 1.09945 X |
| Does the cumulative reading remain inward? | R < X + 2Y − B | R > 2.09945 X |

The numerical bounds use 1.999 × 0.55 = 1.09945. They specify how large R would have to be for reversal. The [previous 1.55 X test](LINK_TRANSFERS.md) used a different remainder, H₃ + M. At the third update that previous remainder is −Y + B + R. Both calculations give the same physical reading.

## 4. Follow the whole pulse

[DriveHistory](LightDeflection/DriveHistory.lean) repeats the identity for every later update. Let hₙ be the signed direct half-screen from layers n+2 and n+3, starting at h₀ = −Y. Let Dₙ and Mₙ be the corresponding projected change and mixed work. For N additional updates the sums run from n = 0 to N−1.

    hₙ₊₁ = hₙ + Dₙ
    Σ Dₙ = h_N + Y
    reading after N+2 updates = −X + 2N h_N + Σ [Mₙ − (2n+1)Dₙ]

If transverse χ tends to zero at the receivers and their neighbors, h_N tends to zero. The signed sum of Dₙ must then approach **+Y**. The sum excluding the three identified exchanges at the third update eventually exceeds 0.999 Y. This is an outward change of the direct term. An inward reading returning toward zero has just such a change. It need never become outward. Also, h_N tending to zero alone does not let us discard 2N h_N.

## 5. A sufficient test for sustained inward readings

[DirectLimit](LightDeflection/DirectLimit.lean) and [DrivePassage](LightDeflection/DrivePassage.lean) prove persistence under four conditions.

1. Transverse χ fades on the screen and its neighbors.
2. Every running sum of Dₙ is at most Y. Equivalently, hₙ never becomes positive.
3. The running sums of (2n+1)Dₙ have a finite common upper bound.
4. The signed running sums of Mₙ converge and stay below a common bound strictly smaller than X.

The proof allows Dₙ to change sign. It looks for the smallest remaining direct magnitude in each finite interval and uses the weighted bound there. As the field fades, this bounds the total accumulated inward direct contribution. That contribution can only increase under condition 2, so it has a finite limit. Condition 4 keeps mixed work from undoing the early inward reading. No assumed power law for decay is needed.

These four conditions have **not** been established for the full launch. The next unresolved calculation is to control R, including the other stencil forces and the mixed contribution. Even a persistent inward fixed-screen signal would require a separate argument for a far-field deflection angle or Einstein's coefficient.
