import LightDeflection.RampTest
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def probeChi (p : Shot) (m k : ℕ) := (p.run k).chi (p.station m) 0
def probeForce (p : Shot) (m k : ℕ) := chiDrive (p.run (k+1)) (p.station m)
def channel (p : Shot) (m k : ℕ) :=
  probeChi p m (k+2) - star alpha * probeChi p m (k+1)

theorem probeDriven (p : Shot) {m : ℕ} (hm : 0 < m) :
    driven alpha (probeChi p m) (probeForce p m) := by
  have away : depth p.j < depth (p.station m) := by rw [p.rangeLaw]; omega
  have z : Dynamic.axial (p.run 0) (p.station m) := by
    simpa [Dynamic.axial,Shot.run,packet,cross,evolve,Dynamic.join,not_le.mpr away]
      using gravityAxial 0 0 (p.station m)
  have o := packetCone p.a p.e p.F (depth p.j) environment.self_of_nhds.1 0
    (p.station m) (by omega)
  exact (drives (show Stage1.FreelyEvolves Wave.tick p.run from launched _ _ _ _ _) z o).1

theorem projectedChannel (p : Shot) {m k : ℕ} (hm : 0 < m) (h : m ≤ k) :
    projected p m (k+1) =
      ((star alpha)^(k+1) * channel p m k).re - (track alpha (probeForce p m) m).re := by
  change (∑ j ∈ Finset.Ico m (k+1), (star alpha)^(j+1)*probeForce p m j).re = _
  rw [Finset.sum_Ico_eq_sub _ (by omega : m ≤ k+1)]
  change (track alpha (probeForce p m) (k+1)-track alpha (probeForce p m) m).re = _
  rw [Complex.sub_re,tracking reference_rotors.1 (probeDriven p hm) (k+1)]
  rfl

theorem channelSum (p : Shot) {m N : ℕ} (hm : 0 < m) (le : m ≤ N) :
    ramp p m N = (∑ k ∈ Finset.Ico m N, star alpha^(k+1) * channel p m k).re -
      ((N-m:ℕ):ℝ) * (track alpha (probeForce p m) m).re := by
  have e := Finset.sum_congr (show Finset.Ico m N = Finset.Ico m N from rfl)
    (fun k hk => projectedChannel p hm (Finset.mem_Ico.mp hk).1)
  rw [rampSum p le,Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] at e
  rw [Complex.re_sum]
  exact e

end LightDeflection.Receiver
