# A different populated background for the Maxwell pulse

[CubeBath.lean](Checks/CubeBath.lean) · [Original measurement](INVERSE_LIGHT.md)

**Result.** The alternative solves the native equations and changes a specific light–matter interaction. Its full deflection coefficient is unknown. No parameter was solved for using the desired coefficient.

## Which changes matter?

A constant phase applied to Ψ everywhere commutes with the full nonlinear update at every time. The adjacent wedge rotates by the same phase, which cancels against the conjugate factor in the χ force. Theorems rotateStep and unchanged cover arbitrary freely evolving histories, all recording lengths, all receiver planes, both flux and its transverse moment, and clock timestamps. Uniformly reversing Ψ is a special case.

In the axial gravitational background the wedge vanishes before illumination. This gives more freedom. Any fixed choice of sign for Ψ at each site preserves the freely evolving background, densities and χ profile. Theorem admissible uses the native update. Once light enters, the wedge need no longer vanish. Theorem valid uses the original finite tandem Maxwell preparation and allows both fields to evolve freely from the two input layers. No sign is imposed on later updates of the combined system.

## A configuration fixed independently of the benchmark

Place the clock source at the lattice origin. Reverse Ψ exactly when at least two of the three integer site coordinates are odd. This period-two rule is symmetric under coordinate permutations and reflections through the origin. It is an additional preparation choice. The equations allow it but have not been shown to select it. The input amplitude, spatial pitch π/3, lens strength convention, radial profile and time step are unchanged.

For the aligned incident diagonal the sign switches between the first two advancing sites. Write P and Q for the original longitudinal Ψ values there at layer two, and A for the directly transmitted χ amplitude at the next site before the coupling correction. The two layer-three transverse χ values are

    original    A (1 + conjugate(Q) P / 361)
    alternate   A (1 − conjugate(Q) P / 361)

Theorem reversal proves the correction is nonzero. sourceChange and sourceDerivative give opposite source-induced changes in this complex amplitude. They do not give opposite deflection angles or establish that its derivative is nonzero.

## What the receivers see

Theorem centered proves zero source-off transverse moment on every plane for every record length with the original moving aperture. Theorem clockLaw recovers the same fractional clock change over the prescribed pre-arrival interval. It does not require detecting a new first hit. Theorem readout computes the exact weak-source limit of the two measured headings divided by that clock change whenever all four control fluxes are positive. It uses the full signed flow including returns. No ray approximation, wavelength fit or simulation enters.

The missing result is the source-on, late-time four-plane response at increasing measured impact, including positivity of the net control fluxes. Neither the early change nor source-off symmetry establishes that limit. Equating the clock normalization to an independently measured gravitational mass also remains open. The original fourth-receiver results refer to a different history.

Local base 284352eb7b57443b422104886e9e9c8839aa8028. Local discovery and cached public search. Existing dependencies unchanged. Reused Dynamic.forced, native, incoming, PulseEntry.entry, gravityMirror, mirrorAdvance, EmptyFar.mirrorBand, Receiver.clockRatio and the measured point response.
