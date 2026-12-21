import LightDeflection.CloudFront
import LightDeflection.StationClock
import LightDeflection.WakeScore
noncomputable section
namespace LightDeflection.Receiver
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 1200000
open LightDeflection.EntranceTiming

/-- The detector is m forward diagonal steps beyond the launch plane.
Pitch, aperture and location may be chosen independently at every resolution. -/
structure Shot where
  a : Launch
  e : ℝ
  F : Patch
  j : CubicSite
  lit : j ∈ F

namespace Shot
variable (p : Shot)
def run := packet p.a p.e p.F (depth p.j) 0
def station (m : ℕ) := nose p.j m
def read (m N : ℕ) := size (p.run (N+1)) (p.station m)
def tailScore (m N : ℕ) := wakeAt p.run (p.station m) m N
def time (m N : ℕ) := watch p.run (p.station m) N
def scale := |p.a.amp|
theorem positive : 0 < p.scale := abs_pos.mpr p.a.lit
theorem rangeLaw (m : ℕ) : depth (p.station m) = depth p.j + 2*(m:ℤ) := atDepth _ _
theorem litPath (m : ℕ) : (back^[m]) (p.station m) ∈ p.F := by
  induction m with
  | zero => exact p.lit
  | succ n ih =>
    rw [Function.iterate_succ_apply,station,LightDeflection.Matter.tipBack]
    exact ih

theorem timeMono (m : ℕ) : Monotone (p.time m) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold time watch
  rw [Finset.sum_range_succ]
  apply mul_le_mul_of_nonneg_left _ (by change (0:ℝ) ≤ 1/19; norm_num)
  apply le_add_of_nonneg_right
  change (0:ℝ) ≤ Real.sqrt _ / 19
  positivity

theorem firstBand {m : ℕ} (hm : 0 < m) :
    (1/3000:ℝ)^m * p.scale ≤ p.read m m ∧ p.read m m ≤ (1/20:ℝ)^m*p.scale := by
  have h := environment.self_of_nhds.1
  refine ⟨?_,(spot p.a p.e p.F _ h m _ (p.rangeLaw m) (p.litPath m)).2⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact (contact p.a p.e p.F (depth p.j) h k (p.station (k+1))
    (by rw [p.rangeLaw]; omega) (p.litPath _)).2

theorem trail {m : ℕ} (hm : 0 < m) (N : ℕ) :
    0.4*p.read m N ≤ p.tailScore m N + 2*(1/20:ℝ)^m*p.scale ∧
    p.tailScore m N ≤ 2*(size (p.run N) (p.station m)+p.read m N) + 2*(1/20:ℝ)^m*p.scale := by
  have h := environment.self_of_nhds.1
  have a := p.rangeLaw m
  have away : depth p.j < depth (p.station m) := by omega
  have z : Dynamic.axial (p.run 0) (p.station m) := by
    simpa [Dynamic.axial,run,packet,cross,evolve,LightDeflection.Dynamic.join,not_le.mpr away]
      using gravityAxial 0 0 (p.station m)
  have o := packetCone p.a p.e p.F (depth p.j) h 0 (p.station m) (by omega)
  have s : size (p.run m) (p.station m) = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have t := packetCone p.a p.e p.F (depth p.j) h k (p.station (k+1)) (by rw [p.rangeLaw]; omega)
    rw [size,run,t.1,t.2.2.1,norm_zero,zero_add]
  have f : Stage1.FreelyEvolves Wave.tick p.run := launched _ _ _ _ _
  have r := (signalBounds f z o m).2
  rw [s,zero_add] at r
  have b : scoreAt p.run (p.station m) m ≤ 2*(1/20:ℝ)^m*p.scale :=
    r.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (p.firstBand hm).2 (by norm_num))
  obtain ⟨u,v⟩ := residualBounds f z o m N
  exact ⟨u.trans (add_le_add_right b _),v.trans (add_le_add_right b _)⟩

end Shot

end LightDeflection.Receiver
