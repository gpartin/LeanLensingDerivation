import LightDeflection.MarkedEntrance
import LightDeflection.FrontThreshold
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

/-- Invert the diagonal transfer without assuming a phase relationship. -/
theorem inverseStep {q b : History} {n : ℕ} {i : CubicSite}
    (hb : Bath b) (t : Arrival q b n i)
    (h : Live (q (n+1)) (back i))
    (r : 13 ≤ ‖(q (n+1)).chi (back i) 2‖) :
    size (q (n+1)) (back i) ≤ 3000 * size (q (n+2)) i := by
  let x := q (n+1)
  let j := back i
  let w := W x j 1
  have p : ‖w‖ ≤ 4700*‖(q (n+2)).psi i 0‖ := by
    rw [t.psi,norm_div,norm_mul,norm_mul,norm_neg,gainNorm,norm_star]
    change ‖w‖ ≤ 4700 * (2/361 * ‖(b (n+1)).chi i 2‖ * ‖w‖ / ‖(361:ℂ)‖)
    norm_num
    linarith only [mul_le_mul_of_nonneg_right (hb.radius (n+1) i).1.le (norm_nonneg w),norm_nonneg w]
  have c : ‖x.chi j 0‖ ≤ 181*‖(q (n+2)).chi i 0‖ + (38/361)*‖w‖ := by
    rw [t.chi,norm_mul,gainNorm]
    let v := star ((b (n+1)).psi i 2)*w /361
    have u : ‖v‖ ≤ (38/361)*‖w‖ := by
      unfold v
      rw [norm_div,norm_mul,norm_star]
      norm_num
      linarith only [mul_le_mul_of_nonneg_right (hb.bound (n+1) i).le (norm_nonneg w)]
    have d : ‖x.chi j 0‖ ≤ ‖x.chi j 0+v‖ + ‖v‖ := by
      simpa using norm_sub_le (x.chi j 0+v) v
    change _ ≤ 181*(2/361*‖x.chi j 0+v‖) + _
    linarith only [u,d,norm_nonneg (x.chi j 0+v)]
  have a : 13 * ‖x.psi j 0‖ ≤ 38*‖x.chi j 0‖ + ‖w‖ := by
    have d : ‖x.chi j 2 * x.psi j 0‖ ≤ ‖x.chi j 0 * x.psi j 2‖ + ‖w‖ := by
      simpa only [show x.chi j 0 * x.psi j 2 - w = x.chi j 2 * x.psi j 0 from
        sub_sub_cancel _ _] using norm_sub_le (x.chi j 0 * x.psi j 2) w
    rw [norm_mul,norm_mul] at d
    have e : ‖x.psi j 2‖ ≤ 38 := h.bounded
    have g : 13 ≤ ‖x.chi j 2‖ := r
    linarith only [d,mul_le_mul_of_nonneg_right g (norm_nonneg (x.psi j 0)),
      mul_le_mul_of_nonneg_left e (norm_nonneg (x.chi j 0))]
  change ‖x.chi j 0‖ + ‖x.psi j 0‖ ≤ 3000*(‖(q (n+2)).chi i 0‖ + ‖(q (n+2)).psi i 0‖)
  linarith only [a,c,p,norm_nonneg ((q (n+2)).chi i 0),norm_nonneg ((q (n+2)).psi i 0)]

end LightDeflection.Receiver
