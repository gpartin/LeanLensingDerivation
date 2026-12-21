import LightDeflection.CyclePhase
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def chiSize (n k z : ℕ) := density ((planeHistory n k).chi (axisCell z))
def psiSize (n k z : ℕ) := density ((planeHistory n k).psi (axisCell z))
def densityShift (f : ℕ → ℕ → ℕ → ℝ) (n k z : ℕ) := |f n (k+1) z - f n k z|
def radialRate (n k z : ℕ) :=
  15 * max |chiSize n (k+1) z - 361| |chiSize n k z - 361| ^ 4 / 19^8

theorem fifthChange (a b : ℝ) :
    |a^5-b^5| ≤ 5 * (max |a| |b|)^4 * |a-b| := by
  let t := max |a| |b|
  have h := le_max_left |a| |b|
  have l := le_max_right |a| |b|
  have p : 0 ≤ t := (abs_nonneg _).trans h
  have step (i j : ℕ) (u : i+j = 4) : |a^i*b^j| ≤ t^4 := by
    rw [abs_mul,abs_pow,abs_pow,← u,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h _) (pow_le_pow_left₀ (abs_nonneg _) l _)
      (by positivity) (by positivity)
  have s : |a^4*b^0 + a^3*b^1 + a^2*b^2 + a^1*b^3 + a^0*b^4| ≤ 5*t^4 := by
    calc
      _ ≤ |a^4*b^0| + |a^3*b^1| + |a^2*b^2| + |a^1*b^3| + |a^0*b^4| := by
        repeat' first | exact le_rfl | apply (abs_add_le _ _).trans; apply add_le_add
      _ ≤ _ := by linarith only [step 4 0 rfl,step 3 1 rfl,step 2 2 rfl,step 1 3 rfl,step 0 4 rfl]
  rw [show a^5-b^5 = (a^4*b^0 + a^3*b^1 + a^2*b^2 + a^1*b^3 + a^0*b^4)*(a-b) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right s (abs_nonneg _)

theorem localLoads (n k z : ℕ) :
    |loadC n (k+1) z - loadC n k z| ≤ densityShift psiSize n k z +
      radialRate n k z * densityShift chiSize n k z ∧
    |loadP n (k+1) z - loadP n k z| ≤ densityShift chiSize n k z + densityShift psiSize n k z := by
  let a := chiSize n (k+1) z
  let b := chiSize n k z
  let c := psiSize n (k+1) z
  let d := psiSize n k z
  have e := fifthChange (a-361) (b-361)
  rw [sub_sub_sub_cancel_right] at e
  constructor
  · change |c+3*(a-361)^5/19^8-(d+3*(b-361)^5/19^8)| ≤ |c-d| +
      (15*(max |a-361| |b-361|)^4/19^8)*|a-b|
    rw [show c+3*(a-361)^5/19^8-(d+3*(b-361)^5/19^8) =
      c-d + 3/19^8*((a-361)^5-(b-361)^5) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/19^8)]
    linarith only [e]
  · change |a+c-(b+d)| ≤ |a-b|+|c-d|
    rw [show a+c-(b+d) = a-b+(c-d) by ring]
    exact abs_add_le ..

end LightDeflection.Receiver
