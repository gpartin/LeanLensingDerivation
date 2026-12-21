# Which part of the late wave can undo the turn?

[PulseTail.lean](LightDeflection/PulseTail.lean) continues the [finite pulse calculation](PULSE_RESPONSE.md). This is the optical weak derivative for the same populated history. The continuing sign on an escaping family remains open.

A lattice site stores the complex χ and Ψ fields. The internal observer compares the transverse carrier crossing two incoming and two outgoing planes. Each plane uses its own forward control normalization. A physical deflection angle also requires a stable direction for the escaping radiation and the shared clock and ruler. A count of sites alone cannot give that angle.

## A cancellation across the whole record

Follow a directed bond from i to j. Let x and y be the zero-source transverse χ amplitudes there. Let g be the part of the transverse response at i that differs between the two sides of the beam, namely half the difference between the weak derivatives at i and its reflection. This uses all three input changes and all induced motion from [PulseResponse](LightDeflection/PulseResponse.lean). The two prescribed transverse layers have zero derivative. Write ⟨u,v⟩ for Re(u conjugate(v)).

For any record of N updates, the [force-weighted sum](LightDeflection/Accumulated.lean) on that bond equals

    Σ(k=0…N−1) ⟨2[y(k) − y(k+2)], g(k+1)⟩
      + ⟨y(N+1) − x(N), g(N)⟩
      + ⟨y(N) − x(N+1), g(N+1)⟩.

The first term samples the change across two updates. The other two terms keep what is still passing through the detector when recording stops. The proof first cancels adjacent terms and then sums the differences exactly. It uses no assumption of final rest. A neighbor returning to the same complex value after two updates gives zero for that interior sample even with a large response at i. A response perpendicular in complex phase to the two-step change also gives zero.

## Brightness and phase

At one interior sample call the two-step change w, the local control z and the odd response g. B is the derivative of the near-minus-reflected intensity and Q is the projection of g on the quarter-turn i z, where i here denotes the imaginary unit. The exact identity is

    4 |z|² ⟨w,g⟩ = ⟨w,z⟩ B + 4 ⟨w,i z⟩ Q.

`contrast` proves B = 4⟨z,g⟩ from the two actual intensities. `earlyPositive` uses [the tandem path order](LightDeflection/PathOrder.lean) to prove B > 0 at the near hit on layer three. There the directed term is positive exactly when the second term on the right exceeds the negative of the first. The coefficient multiplying B can itself have either sign in the algebra. We have not proved its sign for every contributing neighbor. At a dark site keep the original dot product. The phase projection here describes the measured carrier, distinct from the initial loaded Ψ clock advance.

## What a reversal would require

Choose any cutoff K. For each directed bond keep just the interior terms before K. Combine both bond orientations, C19 weights, offsets and plane slopes using the **full** record's forward denominators. Call this partial turn A. It cannot be inferred from a single bright spot or from a shorter record normalized separately.

For later terms and both boundary terms let u be the control factor and v the odd wave response. The control cost uses |u|². The response cost uses only ⟨u,v⟩²/|u|², defined as zero when u vanishes. This is at most |v|². Aggregate the two costs separately using the absolute detector weights, including the impact factor, and call their product D. Theorems `protection` and `reversalCost` give

    (full turn − A)² ≤ D
    A > 0 and full turn ≤ 0 imply D ≥ A².

Thus D < A² protects a positive partial turn. The bound can overestimate the opposing effect because it includes reinforcing contributions too. A large D is inconclusive. The converted response differs from A/√2 by at most √(D/2). `persistence` transfers the inequality to convergent aligned families without exchanging the weak derivative and the long-time limit.

No uniform positive partial turn or sufficiently small late correction has been established on the physical family. A persistent inward angle and the coefficient of four remain undecided. No simulation, independent matter calibration or alteration of the governing equations enters this calculation.
