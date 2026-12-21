# Does background radiation or an expanding ruler change the coefficient?

[Lean module](LightDeflection/BackgroundScale.lean)

The point-source history has no time growth of the local metric ruler at a fixed site. A common unit conversion does not change the ratio. A freely evolving transverse background can change the first weak wave response even when its average field is zero. The size and sign of any correction from cosmological radiation or expansion to the completed deflection remain open.

## What the present point source already contains

The proof uses the complex v40.5 fields, full C19 spring and area coupling, and the centered 1/19 update. Gravity's point_histories and Lensing's environment give positive matter density and time-independent field magnitudes at each site. The fields can still rotate. In actual, both transverse components vanish by gravityAxial. The receiver signalPower is zero everywhere before a transverse disturbance is added. This history supplies a populated background. It does not establish a microwave radiation spectrum.

The local spatial entry is LeanMetric.Interval.spatial(x,z), with x = |χ₂|²/361 and z = |Ψ₂|²/361 in this axial preparation. Its relative length at one site is

    L(k) = √spatial(k) / √spatial(0) = 1.

scaleFixed and noExpansionBias establish this for all times, for each sufficiently weak source and its control. Each angle uses one local scale for its two axes. The two spans may use different scales. Spatial variation between sites, propagation delays, and direct source effects on the wave and the probe are retained. This calculation concerns a local ruler. It does not establish the travel time of an escaping pulse or the behavior of a changing number of lattice sites.

## Radiation test

Use the same point history for both initial layers and add complex transverse χ profiles u and v. Evolve by the native equations. The new trial tests one possible background interaction and does not replace the Maxwell launch.

Let Y(u,v) be transverse χ after the first update at a site. Let t = |v|² there, r = χref − s G with G the C19 Green value, and s the source strength. Compare a disturbance on an identical coherent background with one on a blank background. extraLaw gives

    Y(2u,2v) − 2 Y(u,v)
      = −6 v / 19¹⁰ × [(r² + 4t − 361)⁵ − (r² + t − 361)⁵].

The exterior-area and spring terms cancel in this particular difference by linearity on the initial axial preparation. The radial well survives. For 0 < t ≤ 1, mixedWave proves that subtracting the zero-source reading still leaves a nonzero derivative at s = 0.

In zeroMean the background is equally likely to be the same wave or its negative. Subtract the corresponding background-only output in each case before averaging. The change from the blank-background signal is exactly half the expression above. This refutes automatic cancellation by zero mean. It is a signed field amplitude at one update. It supplies neither a statistical CMB model nor a sign for the escaping angle.

## Changing physical distances

commonUnits keeps the speed conversion when lengths and times change units. coeval cancels an isotropic length factor from a local direction. For a changing ruler compare displacement from the release site measured at different times. Hold clock, reference epoch, speed calibration and trajectories fixed for this measurement test. With P(k) the unpushed PairReflection.stationary current derivative, the measured velocity response is

    V(k) = L(k+1) P(k) + [L(k+1) − L(k)] Σ[t < k] P(t).

The average correction on a window starting at m with N steps is

    Δ = [(V−P)(m+N) − (V−P)(m)] / N.

window and ratioLaw derive the denominator change massScale × Δ. growth proves a strict increase in the first material response when L(2) > 1 and the transverse release is nonzero. This finite witness does not determine the late correction. rulerLimit proves a nonzero limiting coefficient is unchanged precisely when the physically weighted correction vanishes, given positive limiting calibrations in this ruler-only experiment.

## Decision for the complete encounter

Write L and K here for the physical light and matter responses, including their distance weights. If the reference ratio tends to c and both calibrations have positive finite limits, unchanged proves the perturbed ratio still tends to c exactly when

    δL − c δK → 0.

For c = 4 this tests preservation of four only if the reference gives four. A change of clock, a non-coeval angle reading or altered dynamics belongs in the corresponding measured change. Neither the reference value nor the vanishing of this residual for cosmological data was assumed as a conclusion.

The DarkEnergy prepared phase shifts use Δt² = 1/12. RedShift's axial train and early release are distinct histories. The older Paper 120 CMB audit documents a synthetic v39 thermal preparation. None supplies an expanding v40.5 radiative history for the same lens, control, pulse and test body. No simulation was run.
