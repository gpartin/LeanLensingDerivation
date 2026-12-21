# Which field changes can move the two-site probe?

**The charge center of the unpushed control stays exactly at the original midpoint for every update. When the source is turned on weakly, only the part of its area response that differs across that midpoint contributes at first order.** A directed push breaks the reflection symmetry. The calculation below retains the extra term for that preparation.

[Lean derivation](LightDeflection/PairReflection.lean) · [Stability](STABILITY.md)

## What is reflected

Keep one fixed amplitude a, drive v and zero-source control. The inner site j and its outward neighbor swap under the existing lattice reflection R at lateral label lateral(j) + 1. R also permutes the C19 neighbors and preserves the full affected set on every update. Inverting the two fields or changing the source is unnecessary. The reflection acts on the site labels.

Write X for the field W = χ ∧ Ψ on the control, evaluated on layer k+1. Write Z for the derivative of W with respect to the native source strength at zero. The time step is 1/19. Q is the conserved excess matter charge, Q′ its source derivative. Each derivative is taken at fixed finite mesh and time. No simulation enters.

## Free motion at any drive

Define a symmetric real pairing J(F,G). For each directed link from i to l multiply its C19 weight by the inward chart displacement and by

    −Im Σᵤ [conj(Fᵢᵤ) Gₗᵤ + conj(Gᵢᵤ) Fₗᵤ] / 361.

Sum on the complete affected set. The same pairing acts on all three complex components. The exact identities are

    J(RF,RG) = −J(F,G)
    J(X,X) = 2 drift
    J(X−RX,X+RX) = 4 drift.

At v = 0 the two prepared layers are reflection symmetric. The nonlinear update preserves that symmetry, so the free drift is zero at all times and the baseline remains lateral(j) + 1. This statement concerns the center. The charge can spread symmetrically and the fields need not be stable.

At any fixed v the displacement over a window is the sum of J(X−RX,X+RX) over its updates divided by 76 Q. Let A and C be the sums over the same window and links of the two endpoint squared magnitudes of X−RX and X+RX respectively, weighted by absolute chart displacement times C19 weight. Then

    (361 · 76 Q · displacement)² ≤ A C.

In particular, sustained nonzero mean displacement requires a nonzero product of the two mean costs. Small total movement cannot be inferred from the signal at one site. The inequality does not prove that the two parts remain in phase or even maintain a common sign.

## How the source changes the motion

A direct differentiation of the existing normalized current gives the following exact source response at step k for arbitrary drive, with no small-amplitude expansion

    19/(2Q) [ J(X,Z−RZ) + J(X−RX,RZ) − (Q′/Q) J(X,X) ].

At zero drive the second and third terms vanish. Only the reflected difference of the source response survives. At nonzero drive the asymmetry of X couples to the response, and the change of the charge denominator matters. No conclusion about the slow moving limit follows by substituting v = 0 before refinement.

There is also an exact simplification for the moving case. Choose any real number p independently at each endpoint. Define

    Y = Z − (Q′/(2Q) + i p) X
    S(k) = J(X,Y).

The weak response is 19 S(k) / Q. An overall phase change cancels identically. The part of the amplitude change that merely reproduces the charge normalization cancels too. Spatially varying phase changes can still contribute.

## Direct comparison

For any aligned sample whose matter reading is that same record, the exact converted difference for candidate c is

    [beam − (c/4) R₀² (T/ρ)² (19/Q) (S(m+N)−S(m))/N] / √2.

Here R₀ is the measured baseline in labels at the window start, T the control lag, ρ the ambient clock ratio, m the start and N the positive duration in updates. The beam term retains the four signed, normalized optical readings of [Passage](PASSAGE_RULES.md). The 1/4 is the previous conversion factor and cannot determine the value of c.

This calculation does not establish a positive limit of the signed endpoint change for a fixed localized, translating core or a matching physical outgoing light angle. It identifies terms that vanish exactly and a necessary bound for movement. Whether four is selected remains open.

## Verification

Local 330cf96f23d1d8394564776c45533498a5e6c3d8 plus working tree. Reused mirrorAdvance, gravityMirror, mirroredNeighbor, flowArea, allRegular, window, Mobility.rangeStep, PushBalance.radius, opticalLaw and reducedMass. Refreshed local and public discovery. Axial frozen moments, periodic packets and flux assumptions do not decide this two-site experiment. The incremental owner audit passed for 573 modules including 41 new theorems. All 15 dependency pins passed separately.
