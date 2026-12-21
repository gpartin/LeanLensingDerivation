# Three force terms in the early light reading

[Lean proof](LightDeflection/PulseInteractions.lean) · [Prior detector decomposition](PULSE_OVERLAP.md)

**All three interactions now have explicit formulas and magnitude bounds.** Lean also reconstructs the complete early slope from six mirrored pairs of strips. The sign of that weighted sum remains open. In particular, a bound on how large a term can be does not establish which way it points.

This uses the same two-site Maxwell preparation in the populated background, the v40.5 complex χ and Ψ equations and the V3.7 action. The tick is 1/19. The early record has three updates after initial layers 0 and 1. D is the launch depth. The two detector planes are D + 5 and D + 6. The complete angle formula assumes D + 6 < 0. The launch is still upstream. Lattice depth labels are distinct from physical distances measured with the χ-regulated ruler.

## Starting at the source

A prime below means the derivative with respect to source strength at zero, with the launch fixed. The control is the same pulse in the populated medium with source strength zero. Each field has three complex components. The two prepared layers determine their initial derivatives. The source gives the χ radius derivative through the negative C19 kernel. The derivative of the axial Ψ oscillator uses both the population and turn rate. The point-source correction in [matterSlope](LightDeflection/SourceSlope.lean) is retained.

The theorem `native` proves the following rule for every time layer. Use the original control values as coefficients. Differentiate the local forces, then apply the same centered time update to the derivatives. For any field component u, one step reads

    u′(n+2) = 2u′(n+1) − u′(n) + force′(n+1) / 361.

The squared density derivative sums twice the real projection of each component onto its derivative. The derivative of the area χ ∧ Ψ is χ′ ∧ Ψ + χ ∧ Ψ′. The derivative of the restoring factor is 15 (ρχ − 361)⁴ ρχ′ / 19⁸. The proof reuses [the well derivative](LightDeflection/EncounterForce.lean) on the actual control history. Both area terms and the full χ spring enter the update. This is a symbolic differentiation rule. No simulation or fitted coefficient enters it.

## The three interactions

For complex numbers x and y, write ⟨x,y⟩ = Re(x conjugate(y)). The odd response is half the difference of derivatives on opposite sides of the beam. Each lateral moment multiplies a site's projection by its signed distance from the beam axis in lattice coordinates, then sums over the detector screen at the specified depth.

1. **D + 3, the earlier field and its neighbors.** Write z for the layer-three transverse χ control, A for its local multiplier, B for the remaining bond term and X = A z + B for the layer-four control. Let y be the odd response of z, h the odd axial Ψ population response, and dA and dB the odd derivatives of A and B. The previously counted part was c = A y − h z / 361. The remaining field response is e = dB + (dA + h/361) z. The previously unresolved interaction is exactly

       Jᵢ = ⟨B,c⟩ + ⟨X,e⟩
       |Jᵢ| ≤ |B| |c| + |X| |e|.

   The derivative of A includes the full χ well. The h terms cancel when c and e are added. This prevents counting the direct population response twice.

2. **D + 4, the middle layer.** Off-axis sites have zero previous transverse χ amplitude and zero previous odd response. The centerline has zero lateral weight. The complete weighted layer therefore uses only

       Qᵢ = ⟨B,dB⟩
       |Qᵢ| ≤ |B| |dB|.

   This does not remove the area part of B. The derivative dB includes changes at both ends of the bond.

3. **D + 5, the transverse product.** Let a be the receiver's axial Ψ component and P = χ₂ Ψ₀ at a neighbor. The subscripts are component indices. Let ΣwP be the weighted sum over all 18 neighbors and i⁻ the one long diagonal step behind i. With d denoting the odd derivative,

       Tᵢ = (2/361²) [conjugate(da) ΣwP + conjugate(a) dP(i⁻)].

   Seventeen neighbors drop out of the odd change of P because they are on the mirror axis or outside the transverse wave. All 18 remain in the control sum. The proof bounds |ΣwP| by 11.58 |z(i⁻)| and |a| by 8. Both are upper bounds for this control.

## Combining the two detectors

R is the ratio of the two positive forward readings in the control. Put m = 9(1+R). Before estimating T, combine the two projections into a single vector

    Sᵢ = m Xᵢ − (5/4) z(i⁻).

The theorem `three` identifies all three corrections in the previous [overlap calculation](LightDeflection/PulseOverlap.lean). Their sum is the D + 3 moment of J, plus (9 − R) times the D + 4 moment of Q, plus the D + 5 moment of ⟨S,T⟩. The bound retains a cancellation

    |Sᵢ| ≤ (|3m/361 − 5/4| + (136/361)(3m/361)) |z(i⁻)|.

The theorem `combineFirst` proves that the scalar bound is strictly smaller than adding the two separate scalar bounds. The theorem `combinedBound` sums the three estimates with absolute lateral weights. No favorable sign has been assumed for any of the interactions.

## Independent check of the full early reading

The second proof starts with [the original two detector numerators](LightDeflection/PulseRecord.lean). For a strip at lateral offset w, pair each site's value with the mirrored value on the other side. Multiply their difference by w and sum across that strip. The centerline contributes zero. The reach of the stencil leaves only these paired strips.

| Depth | Offsets w on each side | Quantity paired in the full test |
| --- | --- | --- |
| D + 3 | 1, 2, 3 | Full projection ⟨X,c+e⟩ |
| D + 4 | 1, 2 | (9 − R) Qᵢ |
| D + 5 | 1 | Prior contributions and the complete received response, including T |

The Lean definition `test` gives this signed sum. The theorems `six`, `exactAngle` and `inward` prove its exact connection to the original measurement. A positive sum is equivalent to an inward early slope. The six strip pairs contain multiple sites. No strip is a fitted input.

The next unresolved question is whether this sum is positive for the actual source and control normalization. The result concerns one upstream record. It gives no sustained bending claim, no new matter calibration and no decision about Einstein's coefficient of four.
