import LightDeflection.TipDominance
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem priorEmpty (p : Shot) {m k : ℕ} (h : k ≤ m) (hm : 0 < m) :
    Dynamic.axial (p.run k) (p.station m) := by
  have u := p.rangeLaw m
  cases k with
  | zero =>
    have away : depth p.j < depth (p.station m) := by omega
    simpa [Dynamic.axial,Shot.run,packet,cross,evolve,Dynamic.join,not_le.mpr away]
      using gravityAxial 0 0 (p.station m)
  | succ k => exact packetCone p.a p.e p.F _ environment.self_of_nhds.1 k _ (by omega)

theorem kickAtFront (p : Shot) (m k : ℕ) (h : k < m) :
    kickSize p m k = p.read m (k+1) := by
  have hm : 0 < m := by omega
  obtain ⟨a,b⟩ := drives
    (show Stage1.FreelyEvolves Wave.tick p.run from launched _ _ _ _ _)
    (priorEmpty p (Nat.zero_le m) hm) (priorEmpty p (by omega : 1 ≤ m) hm)
  have v := priorEmpty p h.le hm
  have w := priorEmpty p (by omega : k+1 ≤ m) hm
  have x := a.2.2 k
  have y := b.2.2 k
  simp only [v.1,w.1,v.2.2.1,w.2.2.1,mul_zero,sub_zero,zero_add] at x y
  rw [Shot.read,size,x,y]
  rfl

theorem seedKick (p : Shot) (t : ℕ) :
    (1/3000:ℝ)^(t+1)*p.scale ≤ kickSize p (t+1) t ∧
      kickSize p (t+1) t ≤ (1/20:ℝ)^(t+1)*p.scale := by
  rw [kickAtFront p (t+1) t (by omega)]
  exact p.firstBand (by omega)

theorem earlyZero (p : Shot) (m k : ℕ) (h : k+1 < m) : kickSize p m k = 0 := by
  have v := priorEmpty p (by omega : k+2 ≤ m) (by omega)
  rw [kickAtFront _ _ _ (by omega),Shot.read,size,v.1,v.2.2.1,norm_zero,zero_add]

end LightDeflection.Receiver
