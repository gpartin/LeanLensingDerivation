import LightDeflection.FlightAngle
import LightDeflection.FlightCone

/-! Where a nonzero far-field coefficient must appear in the
all-component, full-time measurement. -/
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def station (j : CubicSite) (m : ℕ) := depth j + 2*((m:ℤ)+1)

structure Geometry where
  j : CubicSite
  aligned : j 0 = 0
  side : 2 ≤ lateral j
  before : depth j < 0
  m : ℕ
  n : ℕ
  after : 0 < station j m
  order : m < n

namespace Geometry
variable (g : Geometry)

def u := station g.j g.m
def v := station g.j g.n
def B := impact g.j
def lengthRatio := separation g.u g.v / g.B

theorem uv : g.u < g.v := by
  unfold u v station
  have := g.order
  omega

theorem positive : 0 < g.B := by
  have h : 0 < (lateral g.j : ℝ) := by exact_mod_cast (show 0 < lateral g.j by linarith [g.side])
  unfold B impact
  positivity

theorem lengthPos : 0 < separation g.u g.v := sub_pos.mpr (by exact_mod_cast g.uv)

variable (a : Launch) (e : ℝ)

def Ready := Passage (pair a e g.j) (lateral g.j) g.u ∧
  Passage (pair a e g.j) (lateral g.j) g.v

def result := coefficientAt (pair a e g.j) (lateral g.j) g.u g.v g.B

def sheet (k : ℕ) := scan (pair a e g.j) (station g.j k) (offset (lateral g.j))

def pulseResponse (k l : ℕ) := deriv (fun s => sample (g.sheet a e k) s (l+k)) 0
def signed (k : ℕ) := (∑' l, g.pulseResponse a e k l) / light (pair a e g.j) (station g.j k)
def magnitude (k : ℕ) := (∑' l, |g.pulseResponse a e k l|) / light (pair a e g.j) (station g.j k)

theorem behind (k : ℕ) (h : Passage (pair a e g.j) (lateral g.j) (station g.j k)) :
    g.signed a e k = shift (pair a e g.j) (lateral g.j) (station g.j k) ∧
    |g.signed a e k| ≤ g.magnitude a e k := by
  obtain ⟨C,hC⟩ := h.first
  let U := g.sheet a e k
  have d (n) : DifferentiableAt ℝ (fun s => U s n) 0 := smoothScan _ _ _ _
  let f := fun n => deriv (fun s => sample U s n) 0
  have sm : Summable f := (collect hC (scanStart _ _ _) d).2.2
  have part : ∑ n ∈ Finset.range k, f n = 0 := by
    have eq (n) : f n = deriv (fun s => U s (n+1)) 0 - deriv (fun s => U s n) 0 :=
      ((d (n+1)).hasDerivAt.sub (d n).hasDerivAt).deriv
    simp_rw [eq]
    rw [Finset.sum_range_sub (fun n => deriv (fun s => U s n) 0)]
    have z : (fun s => U s k) = fun _ => 0 := funext fun s => edgeZero a e g.j k s
    have y : (fun s => U s 0) = fun _ => 0 := funext fun s => scanStart _ _ _ s
    rw [z,y,sub_self]
  constructor
  · have p := sm.sum_add_tsum_nat_add k
    rw [part,zero_add] at p
    exact congrArg (fun x => x / light (pair a e g.j) (station g.j k)) p
  · have tail : Summable (g.pulseResponse a e k) := (summable_nat_add_iff k).mpr sm
    have pos : 0 < light (pair a e g.j) (station g.j k) := h.positive
    rw [signed,magnitude,abs_div,abs_of_pos pos]
    apply div_le_div_of_nonneg_right _ pos.le
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm tail.norm

def difference := g.signed a e g.n - g.signed a e g.m
def totalVariation := g.magnitude a e g.n + g.magnitude a e g.m

theorem measured (h : g.Ready a e) :
    g.difference a e = g.result a e * mu * g.lengthRatio ∧
    |g.difference a e| ≤ g.totalVariation a e := by
  have left := g.behind a e g.m h.1
  have right := g.behind a e g.n h.2
  constructor
  · have t := twoPlanes (pair a e g.j) (b:=lateral g.j) (tandemSymmetry g.j) h.1 h.2
    rw [difference,left.1,right.1,result,coefficientAt,t.2.deriv,lengthRatio]
    have Bp := g.positive
    have Lp := g.lengthPos
    have m := mu_pos
    unfold u v at *
    field_simp
  · exact (abs_sub _ _).trans (add_le_add right.2 left.2)

end Geometry

variable (a : Launch) (e : ℝ) (g : ℕ → Geometry)

/-- If the distance between downstream planes grows compared with
impact, bounded late variations force the angular coefficient to zero. -/
theorem boundedZero (ready : ∀ i, (g i).Ready a e)
    (far : Tendsto (fun i => (g i).lengthRatio) atTop atTop)
    {M : ℝ} (bound : ∀ᶠ i in atTop, (g i).totalVariation a e ≤ M) :
    Tendsto (fun i => (g i).result a e) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=M)).div_atTop (far.const_mul_atTop mu_pos)
  apply squeeze_zero_norm' _ h
  filter_upwards [bound] with i hi
  obtain ⟨id,b⟩ := (g i).measured a e (ready i)
  have p := div_pos (g i).lengthPos (g i).positive
  change 0 < (g i).lengthRatio at p
  rw [Real.norm_eq_abs,le_div_iff₀ (mul_pos mu_pos p),← mul_assoc]
  rw [id,abs_mul,abs_mul,abs_of_pos p,abs_of_pos mu_pos] at b
  exact b.trans hi

/-- The signed change required by the benchmark must grow linearly
in the separation-to-impact ratio. -/
theorem fourRequires (ready : ∀ i, (g i).Ready a e)
    (far : Tendsto (fun i => (g i).lengthRatio) atTop atTop)
    (hit : Tendsto (fun i => (g i).result a e) atTop (𝓝 (-4))) :
    Tendsto (fun i => -(g i).difference a e) atTop atTop ∧
    ∀ q : ℝ, q < 4 → ∀ᶠ i in atTop, q * mu * (g i).lengthRatio < -(g i).difference a e := by
  have lower (q : ℝ) (hq : q < 4) :
      ∀ᶠ i in atTop, q * mu * (g i).lengthRatio < -(g i).difference a e := by
    filter_upwards [hit.eventually_lt_const (by linarith : (-4:ℝ) < -q)] with i hi
    rw [((g i).measured a e (ready i)).1,← neg_mul,← neg_mul]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_neg.mpr hi) mu_pos)
      (div_pos (g i).lengthPos (g i).positive)
  exact ⟨tendsto_atTop_mono' atTop ((lower 3 (by norm_num)).mono fun _ h => h.le)
    (far.const_mul_atTop (mul_pos (by norm_num : (0:ℝ)<3) mu_pos)),lower⟩

end LightDeflection.Dynamic.Flyby
