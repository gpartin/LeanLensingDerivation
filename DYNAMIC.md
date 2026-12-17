# Maxwell light entering an evolving gravity background

**The incoming disturbance crosses the boundary and excites matter.** The very first signal gets rapidly weaker with depth. Turning on a weak point source also changes the strength of that early signal. The direction of the outgoing beam remains open.

## 1. Give both fields one history

Think of a wave crossing a boundary. The two sides can move as soon as the wave arrives. Holding one side fixed could change how much of the wave gets through.

[Native](LightDeflection/Native.lean) derives the unrestricted two-layer advance from the C19 incident action, retaining both complex triples, the full on-site terms, the area coupling and the χ spring. It uses Core's incident slope and follows the two-layer construction in LeanDarkMatterDerivation/Base. The proof goes both ways. Every advance satisfies the site variation, and every free history obeys the advance.

[Crossing](LightDeflection/Crossing.lean) uses an exact Maxwell history on one side and Gravity's rotating point-source history on the other. On layers 0 and 1, take the Maxwell values where D(i) = i₁ + i₂ ≤ c and the gravity values elsewhere. Here i is a lattice site, D labels diagonal planes and c is any integer cutoff. From layer 2 onward both sides obey that same free update everywhere. This preparation specifies a sharp initial discontinuity. No reflection coefficient, transmitted fraction, geodesic or continuing drive is prescribed.

On layer n+1 the regions D ≤ c−2n and D > c+2n still agree with the two undisturbed histories. Each of the 18 neighbors changes D by at most two. Only the edge offset (0,−1,−1) can bring a signal to the farthest new plane. Call that predecessor j. The plane count bounds where a change can first be detected. It does not measure physical distance or the light speed.

## 2. Follow the first signal

[Beam](LightDeflection/Beam.lean) chooses a transverse Maxwell carrier along (0,1,1) with χ polarization along axis 0 and bias along axis 2. Amplitude a and bias b are nonzero with a²+b²=361. For example a=1 and b=√360. The identities allow all phase scales, including degenerate choices. A traveling-light interpretation requires a propagating carrier. This is a plane preparation of infinite extent.

Write u = χ₀ and v = Ψ₀ for components along axis 0, and R = χ₂ and P = Ψ₂ for components along axis 2. These subscripts index components. The vacuum scale remains 19. The complex area component is W = uP−Rv. A bar means complex conjugation. The time step is 1/19 and g = 2/361.

At a newly reached site i, its own previous fields still match the unperturbed gravity history. All but one of its neighbors match too. Subtracting the free gravity update cancels the common terms exactly. [Edge](LightDeflection/Edge.lean) gives

    u_new(i) = g [u(j) + conjugate(P(i)) W(j) / 361]
    v_new(i) = −g conjugate(R(i)) W(j) / 361
    ΔR_new(i) = g ΔR(j)
    ΔP_new(i) = 0

Here Δ means the difference from the undisturbed gravity history. All right-hand fields are on the preceding layer.

* **First crossing, layer 2 at D=c+2.** The Maxwell side has Ψ=0 so the incoming W vanishes. Only u of the two transverse components changes, with amplitude g|a|. The site already contains axial matter P, so it now has W=uP ≠ 0.
* **Second crossing, layer 3 at D=c+4.** That area reaches the next site. The transverse matter component v is forced to be nonzero. [Hits](LightDeflection/Hits.lean) keeps both complex phases in this calculation.
* **Every later leading plane.** [Front](LightDeflection/Front.lean) proves that cancellation cannot kill both transverse components. If both vanished, the receiving R would force the preceding W to vanish, then the preceding u and v would both have to vanish. The bounds 14 < |R| < 16 and 0 < |P| < 38 on the undisturbed side follow uniformly for sufficiently small source strength.

On D=c+2n at layer n+1, the combined amplitude satisfies

    0 < |u| + |v| ≤ |a| (1/20)ⁿ.

The factor 1/20 is a conservative bound for each step on the leading edge. A much stronger signal may arrive later. The result places no such bound on the wave behind that edge.

## 3. Separate the two local modes

The point family at zero source strength still has a rotating, populated background. Use this reference to separate the transverse change at each newly reached site. Before arrival both transverse fields vanish, so their new values give their one-step increments. The common kinetic prefactor cancels in a fraction.

Set X = |R|²/361, Z = |P|²/361 and t = conjugate(R)P/361 just before arrival. The transverse spring matrix in field coordinates is

    [ 1+Z      −conjugate(t) ]
    [ −t        X            ].

Its larger and smaller eigenvalues F and L come from the earlier optical calculation. [Weights](LightDeflection/Weights.lean) checks the two complex eigenvectors and orthogonality, retaining the relative phase. [Projection](LightDeflection/Projection.lean) decomposes the actual leading increments in that basis. The first pair is proportional to (1,0). The second is proportional to (1+Z,−t), because the zero-strength background is spatially uniform at equal times.

| Local reading | Fraction of transverse kinetic change in the slow eigenspace |
| --- | --- |
| First site | w = (X−L)/(F−L), about 18.4542% |
| Next site | L²w / [F²(1−w)+L²w], about 2.8186% |

The faster eigenvalue weights the second leading sample more heavily. These percentages describe two different sites at first arrival. They are local squared-increment fractions. Neither counts all the energy crossing a detector. Both exceed the earlier 1.444–1.446% optical threshold numerically. Substituting either into the [full-flash calculation](LENSING.md) would require a new transport proof.

## 4. Isolate what the source actually changes

Even with zero source strength the interface generates a matter response. [ResponseEdge](LightDeflection/ResponseEdge.lean) varies only the source strength s and measures the squared transverse Ψ component at the second leading site. This also gives its contribution to the local kinetic term up to the fixed time-step factor.

    M(s,i) = |v_new(i)|² = C r(s,i)² ρ(s,j)
    C = g⁴ a² / 361²

Here r is Gravity's unperturbed χ radius and ρ its matter population. The receiver contributes the radius and the preceding site contributes the population. Both vary. With r₀ = 15.130466, ambient population ρ₀, Gravity's well slope S and C19 Green kernel G, the off-source derivative is

    M′(0,i) = 2 C r₀ [r₀² S G(j) − ρ₀ G(i)].

The shrinking receiver radius and the changing population push in opposite directions. The radius effect wins at large distance. Reusing Gravity's Green limit for both sites gives

    lim |i| M′(0,i) = 2 C r₀ (r₀² S − ρ₀) / (4π) < 0.

The limit is in lattice radius |i|. For each sample the cut is D(i)−4, keeping the site on the same second-arrival plane relative to the boundary. One can stay on a fixed plane and move laterally far from the source. This is a derivative at zero strength followed by a large-distance limit. The inverse-distance response concerns local squared amplitude. It does not measure an angular deflection.

## 5. What would settle the bending direction?

The [finite-pulse extension](PULSE.md) compares a localized illuminated launch with a matched unilluminated transition. The first illuminated diagonal arrival has positive forward and zero sideways work in the launched component. The full off-center pulse still requires bounds on the later arrivals and on conversion between components. The earlier threshold applies if those currents justify the optical readout. A single nonzero sample or a reduction of intensity cannot settle the sign.

## Verification

Run `python verify.py`, `python check_pins.py` and `python check_dynamic.py`. The last check uses an independent real eigenvector projection and static arithmetic only. The Lean audit covers `Dynamic.transmission`, `Dynamic.twoReadings`, `Dynamic.fractions`, `Dynamic.signalLaw` and `Dynamic.distantResponse` along with the rest of the library.
