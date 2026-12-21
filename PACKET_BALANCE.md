# Does the Maxwell packet balance change the measured deflection?

19 December 2026 · Local comparison

**The two signed readings agree up to a term at the endpoints of the recording.** This term drops out of the first-order angle when the reference signal is stationary at both ends of the recording on all four planes. The comparison leaves the size of the angle open.

## Main and related proofs

Local main merged `1f32a77` with the preserved local `330cf96` at `aee03d1`. Both upstream changes concerned GitHub configuration. All 385 pre-existing local changes and untracked files retained their hashes through the pull. The refreshed C19 index covered 20 public repositories and 23 local checkouts. The public declarations showed no change since the preceding refresh. For the 19 other registered public repositories, the Lean blobs at local HEAD matched public main. Local experiments are distinct from public releases.

| Source newer than the lensing dependency or relevant to the audit | Use in the comparison |
| --- | --- |
| [Maxwell packet balance](https://github.com/gpartin/LeanMaxwellDerivation/blob/880d86a25bf6af6e7746e4ba72f451f371d12b4a/Packets/MaxwellPackets/Balance.lean) | Supplies the actual forced work law and the signed energy flux. The crossed-wave example `opposite` also shows why substituting a different optical momentum diagnostic can reverse a sign. That example uses a different preparation. |
| [Metric packet readout](https://github.com/gpartin/LeanMetricDerivation/blob/78c2e905633ab54fa332d88a42b35d6fb9e3e9d6/LeanMetric/PacketReadout.lean) | The clock limit needs control of the residual. It does not yield the independent acceleration of the slow probe. |
| Dirac spectral tails, Lorentz moving fringe, Klein–Gordon small-data estimates and dark matter clock inference | These concern free propagation, vacuum measurements, finite windows or inference. None supplies both a stable probe and a full encounter on the populated point history. |

## Same field and normalization

[PacketBalance.lean](Checks/PacketBalance.lean) uses both real and imaginary parts of the same complex transverse component χ[0]. Multiply the sum of the two Maxwell readings by 361 to undo the squared tick of (1/19)². Let U be that component, i a site, j its neighbor and w the directed C19 weight. Define

    J(n,i) = |U(n+1,i) − U(n,i)|²
    S(n,i,j) = w [J(n,j) − J(n,i)] / 4.

The local difference in energy is the sum of S over the neighboring links. The sum over the entire support cancels by translation at every step (`totalEnergy`). This equality compares the two energy definitions at the same time. The field can still exchange energy with its surroundings.

The flux difference on one link at step n is S(n+1) − S(n). All the intermediate terms cancel when summed, including during returns. For any fixed detector weight, `receiver` gives

    lensing net − scaled Maxwell net = weighted plane sum of [S(N) − S(0)].

This identity holds at finite source strength with no endpoint hypothesis. It counts return crossings with their signs.

## What the detector must show

The launch of this component is source independent. At the final reading, if the zero-source signal has U(N+1) = U(N) at both ends of each crossing link, the derivative of J is zero even if the derivative of U is large. This gives equality of the signed first variations (`weakNet`). If the initial reading also has U(1) = U(0), the control denominators agree. Applying this test on both incoming and both outgoing planes gives the angle identity (`angle`). Nonzero usable denominators are still needed for a physical reading.

A late tail may violate the endpoint test. In that case keep the correction in `receiver`. No clearing time, positive transmitted flux, slow-matter calibration K or vanishing L − 4K follows here. Neither separate positive and negative crossing totals nor an arbitrary electromagnetic observable are covered.

## Reproduce

Run `python -X utf8 check_packet_balance.py` from the lensing checkout with sibling Maxwell `880d86a`, its Packets library and Lorentz `94c3efd` built. This comparison uses a separate search path. It keeps the production manifest unchanged. All 14 supplementary theorems passed the axiom check with only propext, Classical.choice and Quot.sound allowed. The separate incremental owner audit checked 576 modules, with 15 dependency pins verified. No simulations were run.
