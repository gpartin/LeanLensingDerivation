# What the four receivers can detect

`Checks/ImpactResponse.lean` uses the Stage 2 point history, the joined Maxwell preparation, the free nonlinear update, and the four plane flux moments. The site j is the vector from the source to the reference clock at beam center. For a transverse encounter take j on the transverse clock line. The source location in beam coordinates is −j. No identification of a lattice spacing with a measured distance is required.

The input Setup fixes the launch, pitch, aperture, upstream cut and a mirror-symmetric sign pattern on Ψ. It covers constant signs and the majority pattern about zero. Only the four plane coordinates of Flight are used. The surrounding population is the Stage 2 one, with its phase and load linked to the same source. A pre-arrival clock window and strictly positive source-off integrated flux at each plane are required to interpret a record.

## Exact results

* `measured` gives the small-source limit of the difference of the two arctangent headings divided by the fractional loss on the local clock. This is a derivative at zero strength, with no finite-strength truncation.
* `doubled` isolates the part that can turn the beam. Subtract the reflected point profile from the original, normalize by the clock derivative, and apply the full four-plane derivative. This gives twice the coefficient. The factor two comes from subtracting a mirror image. It is independent of the target.
* `fixedRecord` gives zero in the far-source limit for every fixed finite record and fixed apparatus. On its finite causal region the normalized point field becomes spatially constant and the point load vanishes. Mirror symmetry removes that common response.
* `fullGain` allows the apparatus to change. To reach four the product of the derivative norm and the normalized contrast norm must eventually exceed every number below eight in the nested limits. This necessary bound does not determine sign.
* `tailRequired` keeps the apparatus fixed. If the full coefficient tends to four, the change in coefficient beyond any fixed prefix must itself tend to four. This difference includes the changes in the flux denominators. It is not energy in an isolated part of the pulse.
* `noCommonCut` excludes four if one fixed prefix eventually stays within three coefficient units of every sufficiently late record across increasing impact. Three is only a strict gap below four for this exclusion test.

## Scope

The physical question takes the weak-source limit, then long recording, then large impact. The fixed-record zero takes impact large before the recording grows. No interchange of limits has been proved. For a growing flight the signed transfer of the reflected difference remains unknown. No value for the full coefficient follows from the fixed-record zero alone.
