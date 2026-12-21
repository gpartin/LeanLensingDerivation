# The hard cut changes what enters the lensing experiment

**For a finite Maxwell patch at fixed physical wavelength and bounded physical depth, the edge carries asymptotically all the initial transverse carrier energy. The global forward momentum per unit initial carrier energy tends to zero.** The first update also has zero limiting advance of the whole carrier energy center in depth labels per update. This invalidates identifying that launch speed with the uncut Maxwell wave speed. It leaves open what subsequently arrives at a receiver.

[LaunchEdge proofs](LightDeflection/LaunchEdge.lean) · [Actual launch](LightDeflection/Packet.lean) · [Optical response](OPTICAL_REFLECTION.md)

## What was tested

The active set consists of sites in the finite patch with depth at most the cut. On the first two layers the measured component χ[0] there is exactly the Maxwell wave. It is zero outside. The rest of the fields include a vacuum half-space and the distinct populated history. At zero source every site starts below the [escape thresholds](ESCAPE.md). This does not provide a stability guarantee for later layers. The half-space splice is not a compact perturbation of the populated control.

The launch energy E here is the positive Carrier.energy summed over the patch and its one-step expansion. Carrier.offEnergy gives zero outside. The blank has zero carrier energy. E is not the total energy of the populated background or the sum of all field energies.

## The finite inequality

Let S be the sum of squared transverse amplitudes. Let L be the depth span in lattice labels including two extra labels for a stencil step. Split E into the time difference and links within the patch (I), plus all remaining links (R). Links with both endpoints outside contribute zero. The stencil includes a link that decreases depth by two. Where that link leaves the active patch, the link alone costs half the squared amplitude at the starting site.

Weight the squared amplitude at each site by the difference between an upper depth label and its own depth. Summing the shift of this product by the two-label link cancels on the expanded support. The uncancelled endpoint cost gives S ≤ L R. The proof works for disconnected sets and holes.

Let e be the spatial phase increment and φ the temporal phase step. Each retained time diagonal changes phase by at most 2|e| + |φ|. The squared chord is at most the squared angle times the squared amplitude. With the actual C19 weights, this gives

    E = I + R
    |forward momentum| ≤ I ≤ 181 (2|e| + |φ|)² L R.

The edge links contribute zero initial momentum because their missing endpoint vanishes on both layers. The interior bound follows from the previously proved link-square inequality. The sign is retained in the momentum equation itself.

## Refinement and the whole encounter

For mesh scale h tending to zero, take e/h and hL to finite limits, with a nonempty launch. The Maxwell phase derivative bounds |φ| by a constant times |e| near zero. Hence R/E tends to one and the forward momentum divided by E tends to zero. The amplitude cancels even for a changing amplitude. More generally e → 0 and e² L → 0 suffice. This excludes extrapolating from the fixed π/3 test to a fixed physical wavelength by simple rescaling.

For every positive number N of updates let J be the carrier energy first moment about an arbitrary fixed depth origin. Let P be its initial directed momentum. The exact full-window identity is

    [J(N) − J(0)] / (N E) = 2P/E + correction(N) / (N E).

The correction adds each step's energy exchange moment and directed force impulse, with each preceding impulse counted twice on every later step. The pure spring cancels from the global momentum update. The first correction vanishes and the first step conserves carrier energy. Over arbitrary later windows the entire surviving normalized advance must come from the correction in this limit. The correction need not vanish, even at zero gravitational source. A changing carrier energy also makes this normalized moment different from a centroid recomputed using the surviving energy.

A selected forward branch could still carry a detectable signal after separation. A vanishing net launch rate allows large opposed contributions. This calculation does not decide the escaped fraction, its direction, the weak gravitational angle or the matter calibration. A smoothly tapered preparation or a different wavelength limit would require separate justification. No preparation was changed.

## Verification

Owner 330cf96f23d1d8394564776c45533498a5e6c3d8 plus local work. Reused Transport.constantModulus, Wave.phase_derivative and carrier_density, Carrier.energy, squareBound, fullShift, the Route B momentum and first-moment derivations generalized to arbitrary supports, OpticalReflection.evolveStep and the original packet. Local and refreshed public discovery checked. The Maxwell plane and the finite dark-matter readings do not give the launch-energy limit. The 576-module incremental owner audit passed with 46 new theorems, as did the 15 dependency pins. No simulations.
