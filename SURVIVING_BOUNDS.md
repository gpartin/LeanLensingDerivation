# Stage 14i · How much change would erase the inward signal?

**For the two-plane launch at every fixed observation time, the product of the change in the force factor and the change in field motion is too small to reverse the early inward reading at sufficiently weak source strength.** We also have an explicit minimum squared change required for reversal at any time. The remaining signed contribution can still act at the same order as the early turn. The final sign for the actual pulse is open.

All results use the existing nonlinear evolution. The reference is a second exact solution with the same launch and zero source strength. The ambient medium remains populated. No simulated trajectories, imposed rays, or static-field approximation enter.

## 1. Bound what survived Stage 14h

Reuse the [six-site screen and balance](ACCUMULATION.md). Write T₂ for the early sideways reading and T(N+2) for the reading after N further work samples. These are cumulative component-0 readings. With positive offset, negative is toward the source. We need a positive forward reading to interpret a direction.

Let F denote the earlier threshold, L(N) the accumulated boundary and remaining interaction, Z the balance moment and M the quartic endpoint moment. Group the two endpoints with L to obtain a finite-time identity

    J(N) = L(N) − 2[Z(N+2) − M(N+2)]
    T(N+2) = F − J(N).

[InteractionBound](LightDeflection/InteractionBound.lean) first bounds the surviving interior term H by itself on any interval. At each site take |crossLoad| + |stepLoad| plus a bound for the two time orders of the area interaction. For each area product use the earlier pairCost(a,b) = (|a|²+|b|²)/2, keeping the C19 weights, the divisor 361 and the self subtraction in the bound. Multiply by the absolute lateral arm and sum over the six sites and the interval. This controls the magnitude of the signed H sum. It counts symmetric activity on both sides and omits work crossing the boundary. A sharper test keeps both contributions together.

## 2. Subtract the matched reference before estimating

For each oriented bond, the existing [current](LightDeflection/Current.lean) uses the real product of a force factor and a centered field change. Use a and b for the actual factors, c and d for the reference. For χ the factors are pullC and dc. For Ψ they are pullP and dp. The centered change is the value at n+2 minus the value at n. Write ⟨a,b⟩ = Re(a conj(b)). The exact work difference is

    ⟨a,b⟩ − ⟨c,d⟩ = ⟨a−c,d⟩ + ⟨c,b−d⟩ + ⟨a−c,b−d⟩.

The first two products change one factor at a time. Both factors change in the last product. The differences themselves use the full nonlinear fields. Calling the first two products a derivative would require another limit.

[WorkDifference](LightDeflection/WorkDifference.lean) applies the split to both fields and both orientations with the original weights. Let P(N) sum the first two products with their signs over N late updates, starting at sample 2. E(N) sums pairCost(a−c,b−d) with absolute projection weights and the bond factor w/2, including both orientations and both fields. R(N) does the same for pairCost(c,d). E(N) and R(N) are nonnegative sums of squared factors in the work formula. Both serve as mathematical bounds.

Reflection makes the cumulative sideways reference reading zero at every cutoff. [NetBound](LightDeflection/NetBound.lean) therefore gives

    |T(N+2) − T₂ − P(N)| ≤ E(N)
    |J(N) − (F − T₂ − P(N))| ≤ E(N).

The second line directly bounds the accumulated interaction with both endpoint corrections. Under the earlier clearance conditions those corrections vanish. If P(N) converges and E(N) is bounded, [LimitBound](LightDeflection/LimitBound.lean) supplies convergence of T and, with clearance, the corresponding interval for L itself. The signed P(N) sum can converge by cancellation.

## 3. What is proved for our actual launch?

Take the two-plane preparation, lateral offset at least 2, and source strength s approaching zero from above. [Quadratic](LightDeflection/Quadratic.lean), [PacketBound](LightDeflection/PacketBound.lean) and [WeakBound](LightDeflection/WeakBound.lean) reuse differentiability of the actual finite-time solution and the earlier strictly negative first variation. For each fixed N,

    −T₂(s)/s → m > 0
    E(N,s)/s² → a finite coefficient depending on N.

Thus E(N,s) < −T₂(s)/2 for sufficiently small positive s. If the reading has become zero or outward at that cutoff, P(N,s) must exceed half the early inward magnitude. The simultaneous change term by itself cannot do it there.

The permissible source strength may shrink with N. For example, the scalar expression N s² has a finite quadratic coefficient for every fixed N, yet reaches order s when N is of order 1/s. This example illustrates the order of the limits. It makes no prediction about the fields.

## 4. How large can the other two products be?

For any nonnegative scale t, use 2t |⟨x,y⟩| ≤ |x|² + t² |y|² on each product with x the changed factor and y the reference factor. Sum over the same bonds and time samples. [CrossCost](LightDeflection/CrossCost.lean), [CrossSum](LightDeflection/CrossSum.lean), [Optimize](LightDeflection/Optimize.lean) and [AllTimes](LightDeflection/AllTimes.lean) give

    t |P(N)| ≤ E(N) + t² R(N)
    |P(N)| ≤ 2 √(E(N) R(N))
    |T(N+2) − T₂| ≤ E(N) + 2 √(E(N) R(N)).

This uses only squared factors. It includes R(N) = 0. If the actual signed response P(N) can be evaluated or bounded more tightly, keep the interval in section 2. The absolute estimate can overcount cancellations.

With A = −T₂ > 0, [ReversalFloor](LightDeflection/ReversalFloor.lean) and [Sustained](LightDeflection/Sustained.lean) invert this inequality. Every cutoff with T(N+2) ≥ 0 must satisfy

    E(N) ≥ (√(R(N)+A) − √R(N))².

Below that threshold the cumulative reading is still inward. At equality a zero reading is possible under the bound. Above it the bound permits either sign. The threshold is a bound on squared changes in detector inputs. It is neither a measured energy nor an angle.

## 5. From a finite observation to all time

Suppose E(N) ≤ E and R(N) ≤ R for every N with the same finite constants. The nonnegative series then converge. The scaled bound at t = 1 makes the signed response absolutely summable. The discrepancy is absolutely summable by E. Thus the full lateral reading converges, without any clearance hypothesis. The same interval holds for its limit. In particular the limiting reading lies between T₂ − E − 2√(E R) and T₂ + E + 2√(E R).

If E + 2√(E R) < A, all cumulative lateral readings from layer 2 onward and their limit are strictly negative. Individual ticks can have either sign. A positive finite forward total then gives a negative limiting ratio. [The earlier forward estimate](LightDeflection/Certificate.lean) supplies this condition if the forward square costs are summable and the remaining square cost at some cutoff is smaller than the corrected forward record.

For the actual weak-source family [WeakPassage](LightDeflection/WeakPassage.lean) gives a sufficient test. Find C and R independent of time and sufficiently small positive s such that

    R(N) ≤ R,     E(N,s) ≤ C s²     for all N,
    2 √(C R) < m.

This works because the uncertainty divided by s tends to 2√(C R) and the early magnitude divided by s tends to m. The theorem reversalAlternative quantifies the obstruction at every horizon. For fixed constants with that strict gap, any reversal at small positive s must violate at least one of the two bounds.

## What remains open

The fixed-cutoff theorem leaves the uniform constants C and R undetermined. Neither the strict coefficient gap nor a positive finite forward total has been derived for the actual pulse. An absolute estimate may also be too conservative even when the signed result is inward. The next target is a local-in-space, all-time estimate for the zero-source reference, paired with an estimate for the source-induced differences or a tighter signed bound on P. These results concern six sites and one component. Extending to an outgoing far-field angle also requires aperture and return-flow control.
