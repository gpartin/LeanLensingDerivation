# Stage 14v · Following the transverse wave

**The old detector lost its positive denominator. The transverse measurement stays positive across the same two cuts and still reverses direction.** The net response is inward at cutoff 30, outward at 31 and inward again at 35. This excludes a continuously inward reading across those cutoffs for the upstream launch under the checked inequalities. It leaves the eventual direction of escaping radiation open.

## What we separated

The launch shakes χ along component 0, perpendicular to the launch axis (0,1,1). The matched experiment without a launch has exactly zero motion in this coordinate. That makes it possible to follow energy in the launched polarization without subtracting two large background readings. The surrounding fields still act on this wave. Energy can enter and leave the chosen coordinate, and a disturbance can cross a detector more than once.

We use the component selected by the launch. The name *carrier* refers to its free wave equation. This is a positive quadratic energy for that coordinate. Moving to a different polarization, separating outward modes from inward modes and proving the field becomes free at a distance require further arguments. The background in this experiment contains matter. The vacuum theorem alone cannot make that background transparent.

## Starting from the equations

Let Aᵢ be χ at site i in component 0. This index labels a coordinate, distinct from the reference magnitude 19. Use the native time step h = 1/19. Neighbors j have weights wᵢⱼ of 2 on faces and 1 on edges, adding up to 24. At the middle layer the native equation gives

    (Aᵢ⁺ − 2 Aᵢ + Aᵢ⁻) / h² = 2 Σⱼ wᵢⱼ (Aⱼ − Aᵢ) + Rᵢ
    Rᵢ = −[|Ψᵢ|² + 3(|χᵢ|² − 361)⁵/19⁸] Aᵢ
         + (2/361) adj(Ψᵢ, L Wᵢ)₀

Here ⁺ and ⁻ mean the neighboring time layers. W is the native wedge of χ and Ψ. L is the weighted center-minus-neighbor operator. The adjoint uses complex conjugation as in [Native](LightDeflection/Native.lean). R includes the density, relaxation and coupling contributions. It measures every force beyond the free transverse stencil. It can include self-interaction.

On the actual vacuum histories of the pinned LeanMaxwellDerivation, Ψ vanishes and the χ density is 361. We reuse `Wave.native_wave` and `Wave.carrier_density` to prove R and its work vanish there. In the coupled launch we keep R exactly. The signed work Xᵢ is

    Xᵢ = Re[Rᵢ conjugate(Aᵢ⁺ − Aᵢ⁻)] / 2.

Positive X adds energy to the coordinate. Negative X removes energy from it. It does not establish irreversible absorption.

## Positive energy and signed crossings

[CarrierEnergy](LightDeflection/CarrierEnergy.lean) multiplies the update by the centered displacement using `tickWork` and distributes the stencil over the links using `resolveWork`. Assign the pair of successive layers A and A⁺ the energy

    Eᵢ = (337/2) |Aᵢ⁺ − Aᵢ|²
         + Σⱼ (wᵢⱼ/4) [ |Aⱼ − Aᵢ⁺|² + |Aⱼ⁺ − Aᵢ|² ].

The coefficient 337 is 19² − 24. Every term is nonnegative. Let ⟨x,y⟩ mean Re[x conjugate(y)] and δA = A⁺ − A⁻. The matching signed current into i from j is

    Jᵢ←ⱼ = (wᵢⱼ/2) [⟨Aⱼ, δAᵢ⟩ − ⟨Aᵢ, δAⱼ⟩]
            + (wᵢⱼ/4) [|Aⱼ⁺|² − |Aⱼ⁻|² − |Aᵢ⁺|² + |Aᵢ⁻|²].

The second line accounts for the energy assigned to the two ends of the link. Omitting it changes a finite-cutoff reading. Reversing the link negates the current. Lean proves

    Eᵢ(A,A⁺) − Eᵢ(A⁻,A) = Xᵢ + Σⱼ Jᵢ←ⱼ.

[CarrierPass](LightDeflection/CarrierPass.lean) reuses the finite propagation cone, the axial blank theorem and the plane cancellation proof generalized in [FlightBalance](LightDeflection/FlightBalance.lean). Interior links cancel in pairs. Because both planes start beyond the launch and its neighboring shell, the entire downstream region starts empty. For either plane and every finite cutoff,

    energy now beyond plane = net energy crossing plane + signed work beyond plane.

The moment identity also retains the lateral current inside the region and the moment of the work. The position of stored energy alone cannot replace the crossing location.

## Results for the upstream launch

Use the [Stage 14u](UPSTREAM_PASSAGE.md) depth −2, phase π/3 preparation, lateral coordinate 2, planes 2 and 4. For the source-off record at cutoff 50 the units are native lattice energy. Values below are rounded within 0.000001.

| Plane | Forward | Returned | Net | Work beyond plane | Energy present |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2 | 12.344849 | 3.032548 | 9.312301 | −0.070002 | 9.242299 |
| 4 | 1.857175 | 0.125914 | 1.731262 | −0.783956 | 0.947306 |

At plane 4 the accumulated work downstream removes about 45.28% of the net crossing amount from this coordinate. This is a balance of the whole downstream volume at one cutoff. It is neither a fraction of the original emitted energy nor a measurement of how much gravity absorbs.

For direction, sum the current on all crossing links and weight by their lateral midpoint to obtain its first moment. Divide the moment's weak-source derivative by the source-off net current accumulated to the same cutoff. Subtract the near result from the far result and divide by the plane separation 2. Negative is inward. These are response coefficients, not angles in radians.

| Cutoff | Net response | Forward-only response |
| ---: | ---: | ---: |
| 26 | −0.011008 | −0.009043 |
| 30 | −0.004254 | −0.001434 |
| 31 | +0.007873 | +0.004074 |
| 34 | +0.000713 | −0.001954 |
| 35 | −0.015421 | −0.012072 |
| 42 | +0.000584 | +0.001112 |
| 43 | −0.002401 | −0.000265 |
| 50 | −0.000702 | +0.002301 |

Both net denominators are strictly positive at cutoffs 2 through 50. The net response is inward at 13–15, 18–30, 35–41 and 43–50 and outward at the other tested cutoffs from 2 onward. [CarrierHeading](LightDeflection/CarrierHeading.lean) proves smoothness, exact centering at zero source and the reversal implication for the **same sufficiently small positive source** at cutoffs 30 and 31. The forward-only comparison is an external diagnostic. The two measurements disagree even at the final tested cutoff.

## What would establish escape?

[CarrierEscape](LightDeflection/CarrierEscape.lean) gives a uniform estimate. Suppose the magnitude of the accumulated work at site i, at every cutoff, is bounded by Bᵢ and the sum of Bᵢ over the lattice is finite. Then for any tolerance, every sufficiently distant plane has net crossing and downstream energy within that tolerance **for all cutoffs**. This allows cancellation in time at each site. It places no small-work requirement on the region near the source.

The required spatial bound has yet to be derived for this launch. The result does not ensure positive limiting transmission, convergence of the first moment or decay of returning waves. To claim escaping Maxwell radiation, control the residual forcing along the propagating wave, distinguish returning and trapped parts, and show convergence of the outgoing component and its direction. A populated medium may have its own propagating modes. A proof must check that a free Maxwell component actually survives there.

[Stage 14w](OCCUPIED_MODES.md) resolves the four transverse phases of the uniform populated reference. Bounding the mode changes along the actual pulse remains open.

## Reproduce

```text
python -B -X utf8 analysis/check_carrier.py
python -X utf8 check_pins.py
python -X utf8 verify.py
```

[The check](analysis/check_carrier.py) uses [the existing interval evaluator](analysis/aperture.rs) with the Stage 14u input, 160 fractional bits and overflow checks. It evaluates the constant and linear Taylor coefficients modulo s². There are no simulated trajectories or finite-strength samples. It checks two algebraic forms of each current, forward minus returns, mirror symmetry, and the downstream energy balance at eight cutoffs for both the constant and the derivative. The work is evaluated from the native forces separately from the energy and the plane current. Volume checks extend the dependency set to all downstream sites in the launch cone plus a shell for the energy links.

Lean proves the identities and conditional implications. The interval enclosures, their signs and their correspondence to this launch remain external to the Lean kernel.
