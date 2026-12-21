import LightDeflection.Contact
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

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

def watch (q : History) (i : CubicSite) (n : ℕ) :=
  Wave.tick * ∑ k ∈ Finset.range n, tickRate q (k+1) i

theorem timeBefore (a : Launch) (e : ℝ) (F : Patch) (c : ℤ)
    (m : ℕ) (i : CubicSite) (pos : depth i = c+2*(m:ℤ)) :
    watch (packet a e F c 0) i m = Wave.tick * m * (χref/19) := by
  unfold watch
  have u : ∑ k ∈ Finset.range m, tickRate (packet a e F c 0) (k+1) i =
      ∑ _k ∈ Finset.range m, (χref/19) := by
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    exact controlClock a e F c k i (by omega)
  rw [u]
  simp [mul_assoc]

theorem firstCross (a : Launch) (e : ℝ) (F : Patch) (c : ℤ)
    (m : ℕ) (i : CubicSite) (pos : depth i = c+2*((m:ℤ)+1))
    (hit : (back^[m+1]) i ∈ F) (δ : ℝ) (hp : 0 < δ) (small : δ ≤ (1/3000:ℝ)^(m+1)) :
    let q := packet a e F c 0
    (∀ k ≤ m, size (q (k+1)) i < δ*|a.amp|) ∧
    δ*|a.amp| ≤ size (q (m+2)) i ∧
    size (q (m+2)) i ≤ (1/20:ℝ)^(m+1)*|a.amp| ∧
    watch q i (m+1) = Wave.tick * ((m:ℝ)+1) * (χref/19) := by
  have hb := environment.self_of_nhds.1
  refine ⟨?_,(mul_le_mul_of_nonneg_right small (abs_nonneg a.amp)).trans
    (contact a e F c hb m i pos hit).2,(spot a e F c hb (m+1) i (by omega) hit).2,?_⟩
  · intro k hk
    have z := packetCone a e F c hb k i (by omega)
    rw [size,z.1,z.2.2.1,norm_zero,zero_add]
    exact mul_pos hp (abs_pos.mpr a.lit)
  · simpa using timeBefore a e F c (m+1) i (by omega)

end LightDeflection.Receiver
