# Stage 14o · Where the inward difference comes from

Imagine placing three pairs of detectors just ahead of the pulse. In each pair one detector is closer to the source. At first arrival there is no sideways signal. One update later the closer detector receives more component-0 work along the incoming link in **each** pair. We can now separate two contributions to that difference.

| Contribution | Share of the early inward difference |
| --- | --- |
| Direct transfer involving the regulator field χ | Strictly between 55% and 95% |
| Mixed transfer involving χ and the matter field Ψ | Strictly between 5% and 45% |

Both contributions favor the source. These are bounds on the **difference** between the two sides. They give no percentage of the total pulse energy. The same bounds hold when the three differences are added.

## What the proof assumes

Use the [V1 preparation](LEANPOOL.md) with its nonzero launch factors. The finite patch has a leading site j at lateral offset at least two. Every other prepared site is at least two depth layers behind j. The result holds for all sufficiently small positive point-source strengths s for the specified preparation. The proof gives no numerical upper cutoff on s. The screen stays at the same six lattice sites throughout.

## Follow one link at a time

For a site i, let v be one of its 18 neighbor directions and let k be the site reached by that step. The link weight w is 2 on a face and 1 on an edge. Write χₙ(i) for component 0 at layer n. The brackets denote the real part of the first value times the complex conjugate of the second. The direct term compares the two ways to use the two adjacent layers.

    Hₙ(i,v) = (w/2) [⟨χₙ(k),χₙ₊₁(i)⟩ − ⟨χₙ(i),χₙ₊₁(k)⟩]
    Jₙ(i,v) = Hₙ(i,v) + Hₙ₊₁(i,v) + Mₙ(i,v)

A tick counts one update of the detector. Number the ticks starting at zero. The field starts with layers 0 and 1, so tick 0 uses the newly computed layer 2 and tick 1 uses layer 3.

J is the original signed component-0 work current. M is the mixed term from the χ and Ψ coupling. The second identity reuses `splitLink`. At tick 1 the receiving sites still have zero transverse χ on layers 1 and 2, so H₁ vanishes there. The incoming current at that tick is exactly H₂ + M₁.

For each incoming pair subtract the outer reading from the inner reading. Call the difference X and its direct part Y. [LinkShares](LightDeflection/LinkShares.lean) compares the derivatives at zero source strength. Each derivative is a sum of the same two positive differences of lattice Green function values with different coefficients. Exact inequalities on the two sets of coefficients give the strict bounds separately. Both differences of work vanish at zero, so the strict derivative inequalities persist for sufficiently small positive s. [EntryShares](LightDeflection/EntryShares.lean) restores the common positive launch and link factors, then adds the three pairs.

    0 < X
    55 X < 100 Y < 95 X
     5 X < 100 (X − Y) < 45 X

## Keep the signs at later times

The lateral screen reading uses the opposite sign convention. Positive means outward. For each outer receiver i and its mirror m, compare v with its reflected direction v′. Multiply by the signed lateral step in direction v.

    Fₙ = sideways(v) [Jₙ(i,v) − Jₙ(m,v′)]

[PairLedger](LightDeflection/PairLedger.lean) proves that summing Fₙ recovers the original screen reading at every tick. With the source off, each comparison vanishes separately for the symmetric two-site launch. Four of the 18 directions have zero lateral projection. Three receiver pairs times 14 remaining directions gives 42 signed comparisons. They can share physical links. In particular the link between mirrored receivers contributes at both endpoints. Its current and projection both change sign on reversal. The two endpoint terms add to four times the oriented current because the lateral step has magnitude two.

## What would erase the signal?

Now use X and Y for the three-pair totals. The accumulated reading through tick 1 is −X. At tick 2 the formula for J includes H₂ again. This accounts for another −Y in the centered measurement. It creates no additional energy. Even the rest of tick 2 still contains H₃ and M₂ with unknown combined sign.

For a comparison p, let Rₚ(N) sum its F values from tick 2 through tick N+2 inclusive, subtracting its signed H₂ contribution once. At N = 0 this leaves just the paired H₃ and M₂ terms. [LinkRecord](LightDeflection/LinkRecord.lean) proves the exact identity for every nonnegative integer N.

    accumulated reading after N+3 ticks = −(X + Y) + Σₚ Rₚ(N)
    1.55 X < X + Y < 1.95 X

[LinkBarrier](LightDeflection/LinkBarrier.lean) proves two consequences.

* **Necessary for cancellation or reversal.** At any cutoff with a zero or outward accumulated reading, the remaining signed sum must exceed 1.55 X. At least one of the 42 records must exceed 1.55 X / 42. This is a necessary test. Crossing either lower bound alone cannot establish reversal.
* **Sufficient for persistence.** Suppose each signed record converges and has an upper bound valid at every cutoff. If the sum of those bounds is at most 1.55 X, the accumulated screen reading stays strictly inward from tick count two onward and has a strictly inward finite limit. Opposite transfers on a given record can cancel over time. Absolute summability of the transfers is unnecessary.

The second result is conditional. Neither the [mirrored field equations](MIRROR_DECAY.md) nor the early shares supply these bounds and convergence yet. The next concrete test is the sign of the paired H₃ + M₂ terms at the first unresolved cutoff. For Lean, apply `required` or `lasting` with the first conclusion of `measuredShares`. The latter also needs the bounds and limits described above. All three names are in `LightDeflection.Dynamic.Links`.

A sustained fixed-screen signal would still require a separate connection to the outgoing direction of the full pulse and its deflection coefficient.
