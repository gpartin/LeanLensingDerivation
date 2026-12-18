# Stage 14x · Can the two forward modes bend the pulse together?

**We proved forward transport for the two steady reference waves together. Sustained inward bending of the launched pulse remains open.** The obstacle is measurable. Averaging at the incident spatial frequency discards the difference between the two sides of the beam. A detector that keeps the sites separate retains that difference.

This derivation uses Paper 45 v40.5 / FlatV37, the same two-site launch and the same transverse χ current as [Stage 14v](CARRIER_PASSAGE.md). It builds on the rotating populated reference and symbol 22 in [Stage 14w](OCCUPIED_MODES.md). No simulation, extra force or geodesic rule enters the calculation.

## 1. Add the fields before measuring the current

At a given bond let z and w be the two distinct forward laboratory time multipliers α exp(ix) and α exp(iy), with −π < x < y < 0. The bond goes to an upstream neighbor one or two levels back. Its spatial factor is k = exp(−idπ/3) for d = 1 or 2. All three factors have modulus one. The complex numbers u and v give the two amplitudes at the first middle time, including their starting phases.

At middle time n the amplitudes are zⁿu and wⁿv. The previous layer uses their inverse rotations and the next layer their forward rotations. The neighbor has the same three values multiplied by k. Insert these six inputs into the existing current, before the positive stencil weight. For N samples starting at n = 0, [PairTransport](LightDeflection/PairTransport.lean) gives

    P = 2 Im(k) [|u|² Im(z) + |v|² Im(w)]
    q = z conjugate(w)
    B(N) = Re[ u conjugate(v) Σ_{n=0}^{N−1} qⁿ ]
    J(N) = N P + 2 [Im(z) + Im(w)] Im(k) B(N)
    |B(N)| ≤ 2 |u conjugate(v)| / |q − 1|.

The individual contributions grow in proportion to observation time. The waves alternately reinforce and cancel each other. That extra term stays bounded because their relative phase keeps changing. For fixed nonzero amplitudes P is positive, so every sufficiently long cumulative reading is positive. The onset can depend on the separation of the phases and the amplitudes. This gives no instantaneous sign and no bound uniform over a changing pulse. See `interference`, `exactTransport`, `boundedBeats` and `jointForward`.

## 2. Check what survives the spatial average

Reflect sites about the launch axis. Depth stays the same and the sideways lever arm changes sign. [PairDirection](LightDeflection/PairDirection.lean) proves the following for an aperture closed under this reflection.

* `commonProfile` gives zero accumulated first moment at every plane and every cutoff for the single diagonal spatial profile times any two time records. The records can even change under driving. Wherever the powers are positive the centers therefore stay on axis.
* `traceInvariant` shows that the incident Fourier weight gives the same sum after reflection. `flipMoment` shows that the actual first moment reverses. The two global scores alone lose the orientation information.
* For a site-resolved field F write E = (F + reflected F)/2 and O = (F − reflected F)/2. Each part alone gives zero moment because the current is quadratic. Thus the entire moment is the mixed term M(E+O) − M(E) − M(O). This is interference between the shared and differing parts of the two sides. It includes interference between temporal modes.

The zero applies to the common spatial profile. A localized pulse can change its transverse shape.

## 3. Keep both forward frequencies at every site

[PairWindow](LightDeflection/PairWindow.lean) takes four successive samples at each site. Let T shift the time index forward by one. Let a,b be the forward χ laboratory multipliers and c,d the backward ones. Define

    X = 1 / [(a−b)(a−c)(a−d)]
    Y = 1 / [(b−a)(b−c)(b−d)]
    L(T) = (T−c)(T−d) [X(T−b) + Y(T−a)].

At a and b the gain equals one. At c and d it equals zero. The theorem `isolate` proves that for a sum of those four time dependences, with arbitrary spatial amplitudes, this returns exactly the two forward terms together. The normalization comes from the time multipliers. A raw Stage 14w score has no automatic energy normalization.

**A check on that assumption.** [PairScope](LightDeflection/PairScope.lean) proves that the actual transverse χ and Ψ histories cannot both be sums of just four fixed temporal tones from launch, even allowing different frequency lists for each field. At the site three leading hops ahead, the causal cone gives four silent layers, 0 through 3. The existing `spot` theorem gives a nonzero signal in at least one field at layer 4 for sufficiently weak sources. Any four-tone history obeys a fourth-order homogeneous recurrence, so four zeros force another zero. This rules out that global representation. It leaves late-time behavior and the separate χ-only question open.

Consequently the filter is a calibrated diagnostic for the nonlinear pulse. Its gain away from these four frequencies need not select propagation direction. Its output at n uses samples through n+3, so it cannot be used as a clock for first arrival.

## 4. Derive the sideways term from the native equations

[PairForce](LightDeflection/PairForce.lean) uses `forced`, `launched` and `Carrier.kickSplit`. Let f be transverse χ component 0. At time n+1 let g(n) be the entire acceleration increment, including the on-site force, directed χ–Ψ area coupling and direct χ spring, multiplied by the squared time step.

    f(n+2) = 2 f(n+1) − f(n) + g(n)
    O(f)(0) = O(f)(1) = 0
    O(f)(n) = Σ_{m=0}^{n−2} Σ_{k=0}^{m} O(g)(k).

Empty sums vanish. First accumulate the difference in acceleration on mirrored sites to get a difference in velocity. Accumulate again to get their field difference. The window commutes with reflection and subtraction. Therefore the measured odd part is L applied to this double sum. The forces depend on both evolving fields, so this identity retains feedback.

## 5. Test the sign through the passage

[PairPassage](LightDeflection/PairPassage.lean) proves that the symmetric aperture covering the launch expanded by N+5 contains every contribution. Its current uses the last of three layers at n+2 and the filter reads three further layers. The matched blank has zero transverse χ. For planes t = 2 and 4 and fixed strength s, define

    Pₜ(N) = accumulated signed transverse current through the plane
    Mₜ(N) = accumulated lateral moment from the mixed term above
    A(N)  = M₂(N) P₄(N) − M₄(N) P₂(N).

Both P values must be positive to interpret the centers. On the positive-impact side of the source, inward means the far center lies closer to the source in the signed lateral coordinate. This is equivalent to A(N) > 0. At zero source M vanishes. For fixed N, `pairedInward` gives a sufficient weak-source test using the source derivatives of M and the two zero-source powers.

For a **single fixed strength** and positive powers at every later cutoff, `sustainedIff` gives the exact test for remaining inward after N.

    For every m ≥ 0,
    Σ_{k=0}^{m−1} [A(N+k) − A(N+k+1)] < A(N).

This telescopes. It allows later inward contributions to cancel outward ones and retains the changes in both powers. It supplies no estimate by itself. A strict sign at every finite cutoff can still approach zero.

## What remains

The next calculation is to bound the signed mixed term from the two mirrored force histories, keeping their relative phase and the spatial frequencies away from the carrier. The powers and signed loss above still need estimates for the actual launch. A physical outgoing-angle claim also requires controlling what the four-sample diagnostic omits or admits, and the late-time and distant-plane limits. No claim about the Einstein coefficient follows.

See [V2](V2.md) for scope and verification.
