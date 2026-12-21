import LightDeflection.ChargeRecovery
import LightDeflection.SharedRange
noncomputable section
namespace LightDeflection.ChargeReversal
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.MetricTransfer LightDeflection.MixedOnset
open LightDeflection.ChargeRecovery
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 900000

variable {A : Patch} {w : History} {s : ℝ}

def reversal (x : ℕ → ℝ) : Prop :=
  0 < x 6 ∧ 5 * x 2 / 2 < x 6 - x 5 ∧ x 6 - x 5 < x 2 ∧ x 2 < 0

/-- The gain stays positive, even though the sixth transfer is
more adverse than the entire first loss. -/
theorem back (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < initial A w)
    (prior : ∀ᶠ s : ℝ in 𝓝[>] 0, recovered (ChargeTurn.shift A w s))
    (lo : 0 < 2 * ChargeTurn.slope A w 6 - 5 * MixedOnset.coefficient A w)
    (hi : 0 < MixedOnset.coefficient A w - ChargeTurn.slope A w 6) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, reversal (ChargeTurn.shift A w s) := by
  filter_upwards [prior, beats p q pos 5 2 (-5) (by norm_num; linarith),
    beats p q pos 5 (-1) 1 (by norm_num; linarith)] with s h u v
  norm_num only [Nat.reduceAdd] at u v
  exact ⟨by linarith only [u,h.2.2.2.2.1], by linarith only [u],
    by linarith only [v], h.1.trans h.2.1⟩

theorem breaksBudget (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < initial A w)
    (h : Bath (history s)) (r : recovered (ChargeTurn.shift A w s))
    (b : reversal (ChargeTurn.shift A w s)) (N : ℕ) (n : 0 < N) :
    2 * (-ChargeTurn.change A w 2 s) < drag (fun k => ChargeTurn.change A w k s) N := by
  by_contra! ok
  have e := (protectedWindow p q pos h r N ok 0 n).2
  norm_num at e
  linarith only [b.2.2.1,b.2.2.2,e]

/-- Connect exactly the same mixed preparation to the joint comparison. -/
structure Uses (u : Joint.Probe) (A : Patch) (w : History) : Prop where
  body : u.body = MixedOnset.packet A w
  patch : u.patch = A
  chart : u.chart = fun i => -(lateral i : ℝ)
  startPolar : polar (w 0)
  charge : 0 < initial A w

/-- Newton's diagonal coordinate advances by one when the coordinate chart
advances by two. Convert the observed center before applying the ruler. -/
theorem fullChart (A : Patch) (w : History) (t : ℝ) (j : ℕ) :
    Matter.center (fun i => -(lateral i : ℝ)) A (MixedOnset.packet A w t) (history t) j =
    2 * MixedOnset.position A w t j := by
  unfold MixedOnset.position Matter.center Matter.moment inwardChart
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def gap (A : Patch) (w : History) (m N : ℕ) :=
  ChargeTurn.slope A w (m+N+1) - ChargeTurn.slope A w (m+1)

theorem mean (u : Joint.Probe) (h : Uses u A w) :
    HasDerivAt (Joint.bodyMean u)
      (38 * gap A w u.start u.count / (initial A w * u.count)) 0 := by
  let m := u.start
  let N := u.count
  let x := fun s => ChargeTurn.change A w (m+N+1) s - ChargeTurn.change A w (m+1) s
  have d : HasDerivAt x (gap A w m N) 0 :=
    (ChargeTurn.derivative _).sub (ChargeTurn.derivative _)
  have e : ∀ᶠ s in 𝓝 (0:ℝ), Joint.bodyMean u s =
      38 * x s / (initial A w * N) + Joint.bodyMean u 0 := by
    filter_upwards [environment] with s hs
    have row (t : ℝ) (b : Bath (history t)) :
        Joint.bodyMean u t =
          ((2 * MixedOnset.position A w t (m+N+1) - 2 * MixedOnset.position A w t (m+N)) -
          (2 * MixedOnset.position A w t (m+1) - 2 * MixedOnset.position A w t m)) / Matter.H / N := by
      unfold Joint.bodyMean
      rw [h.body,h.patch,h.chart,Joint.accumulatedBody (MixedOnset.valid A w b)]
      unfold Joint.endpointChange
      rw [Joint.probeStep (MixedOnset.valid A w b),Joint.probeStep (MixedOnset.valid A w b)]
      simp only [fullChart,m,N]
    rw [row s hs.1,row 0 environment.self_of_nhds.1]
    have a := ChargeTurn.step (A:=A) h.startPolar hs.1 (m+N)
    have b := ChargeTurn.step (A:=A) h.startPolar hs.1 m
    unfold ChargeTurn.shift at a b
    have u0 : (N : ℝ) ≠ 0 := by exact_mod_cast u.duration.ne'
    have u1 := h.charge.ne'
    unfold x Matter.H
    field_simp at a b ⊢
    linarith only [a,b]
  exact ((((d.const_mul 38).div_const (initial A w * N)).add_const
    (Joint.bodyMean u 0))).congr_of_eventuallyEq e

theorem weighted (a : Joint.Sample) (h : Uses a.p A w) (g : ℝ) :
    g * Joint.material a =
      (38 * g * a.massScale / initial A w) * (gap A w a.p.start a.p.count / a.p.count) := by
  have e := (Joint.bodySlope a.p a.smoothChange a.smoothAmount).unique (mean a.p h)
  unfold Joint.material
  rw [e]
  ring

theorem outwardMean (a : Joint.Sample) (h : Uses a.p A w)
    (m : a.p.start = 1) (n : a.p.count = 4)
    (hi : 0 < MixedOnset.coefficient A w - ChargeTurn.slope A w 6) :
    Joint.material a < 0 := by
  have e := (ChargeTurn.derivative (A:=A) (w:=w) 2).unique ChargeTurn.second
  have y := weighted a h 1
  rw [one_mul,gap,m,n] at y
  norm_num at y
  have ps := h.charge
  have pc := a.scalePos
  rw [y]
  exact mul_neg_of_pos_of_neg (by positivity) (by rw [e]; linarith)

/-- Positive inward light cannot give a positive coefficient on the
reversal window. No hypothesis on light enters the matter sign. -/
theorem mismatch (a : Joint.Sample) (h : Uses a.p A w)
    (m : a.p.start = 1) (n : a.p.count = 4)
    (hi : 0 < MixedOnset.coefficient A w - ChargeTurn.slope A w 6)
    (ω : ℝ) (lit : 0 ≤ Joint.optical a ω) (c : ℝ) (hc : 0 < c) :
    0 < deriv (Joint.pairedRead a c) 0 := by
  rw [(Joint.pairedSlope a c ω).deriv]
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg hc (outwardMean a h m n hi)).trans_le lit)

/-- The source and ruler factors are inside this endpoint functional.
The sum is over the native current links, including charge outside the core. -/
def endpoint (a : Joint.Sample) (A : Patch) (w : History) (g : ℝ) (j : ℕ) :=
  (38 * g * a.massScale / initial A w) * ChargeTurn.slope A w (a.p.start+j+1)

theorem endpoints (a : Joint.Sample) (h : Uses a.p A w) (g : ℝ) :
    endpoint a A w g a.p.count - endpoint a A w g 0 =
      g * Joint.material a * a.p.count := by
  rw [weighted a h]
  have hn : (a.p.count : ℝ) ≠ 0 := by exact_mod_cast a.p.duration.ne'
  unfold endpoint gap
  simp only [Nat.add_zero]
  field_simp

variable {ι : Type} {F : Filter ι} {a : ι → Joint.Sample}
  {D : ι → Patch} {z : ι → History} {g : ι → ℝ} {K : ℝ}

theorem requiredGrowth (use : ∀ i, Uses (a i).p (D i) (z i))
    (cal : Tendsto (fun i => g i * Joint.material (a i)) F (𝓝 K))
    (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ i in F, (K-ε) * (a i).p.count <
      endpoint (a i) (D i) (z i) (g i) (a i).p.count -
      endpoint (a i) (D i) (z i) (g i) 0 := by
  filter_upwards [cal.eventually (lt_mem_nhds (show K-ε < K by linarith))] with i hi
  rw [endpoints (a i) (use i)]
  exact mul_lt_mul_of_pos_right hi (by exact_mod_cast (a i).p.duration)

/-- A bounded current derivative after physical weighting, even if
strictly positive for the entire flight, cannot give positive mean fall.
This is conditional. Bounded fields do not imply the tangent bound. -/
theorem noBoundedCalibration [F.NeBot] (use : ∀ i, Uses (a i).p (D i) (z i))
    (long : Tendsto (fun i => ((a i).p.count : ℝ)) F atTop)
    (cal : Tendsto (fun i => g i * Joint.material (a i)) F (𝓝 K)) (k : 0 < K)
    (B : ℝ) :
    ¬ ∀ᶠ i in F, endpoint (a i) (D i) (z i) (g i) (a i).p.count -
      endpoint (a i) (D i) (z i) (g i) 0 ≤ B := by
  intro bad
  obtain ⟨i,hi,hb,hl⟩ := ((requiredGrowth use cal (K/2) (by positivity)).and
    (bad.and (long.eventually (eventually_gt_atTop (B/(K/2)))))).exists
  have v : B < ((a i).p.count : ℝ) * (K/2) :=
    (div_lt_iff₀ (by positivity : 0 < K/2)).mp hl
  linarith only [v,hi,hb]

/-- Uniform phase drift can grow without bound and still has zero
projection onto the charge response. Only phase differences survive. -/
theorem relativePhase (x y u v : ℂ) (a b : ℝ) :
    (star u * y + star x * v).im =
    (star (u - Complex.I * a * x) * y + star x * (v - Complex.I * b * y)).im +
      (b-a) * (star x * y).re := by
  simp [Complex.mul_im,Complex.mul_re]
  ring

def projected (A : Patch) (w : History) (n : ℕ) (α : CubicSite → ℝ) :=
  let f := W (MixedOnset.packet A w 0 n)
  let r := fun i k => ChargeTurn.rateAt A w n i k - Complex.I * α i * f i k
  ∑ i ∈ reach A n, ∑ d : C19Neighbor,
    (inwardChart (nb i d)-inwardChart i)*c19Weight d *
      (-(1/361)*∑ k, (star (r i k)*f (nb i d) k + star (f i k)*r (nb i d) k).im)

def shear (A : Patch) (w : History) (n : ℕ) (α : CubicSite → ℝ) :=
  let f := W (MixedOnset.packet A w 0 n)
  ∑ i ∈ reach A n, ∑ d : C19Neighbor,
    (inwardChart (nb i d)-inwardChart i)*c19Weight d *
      (-(1/361)*∑ k, (α (nb i d)-α i) * (star (f i k) * f (nb i d) k).re)

theorem split (A : Patch) (w : History) (n : ℕ) (α : CubicSite → ℝ) :
    ChargeTurn.slope A w n = projected A w n α + shear A w n α := by
  unfold ChargeTurn.slope projected shear
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← mul_add,← mul_add,← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  exact relativePhase _ _ _ _ _ _

theorem uniform (A : Patch) (w : History) (n : ℕ) (c : ℝ) :
    ChargeTurn.slope A w n = projected A w n (fun _ => c) := by
  rw [split A w n (fun _ => c)]
  simp [shear]

/-- The native angular derivative at the unperturbed exterior phase.
The real and imaginary coordinates are supplied by rotorMatch. -/
def spin (i : CubicSite) := -(Matter.H * Matter.g * dclock i) / S

theorem rotorDerivative (i : CubicSite) (hi : i ≠ 0) :
    turn i 0 * deriv (pitch i) 0 - pitch i 0 * deriv (turn i) 0 = spin i := by
  rw [turnZero,pitchZero,(pitchSlope i hi).deriv,(turnSlope i hi).deriv]
  unfold spin
  have s := positiveS.ne'
  field_simp
  linear_combination - (Matter.H * Matter.g * dclock i) * (Ssq - sinLaw)

/-- Pull out the exact linearly accumulating background phase.
No assumption that the actual wave follows that phase. -/
def remainder (A : Patch) (w : History) (n : ℕ) :=
  projected A w n (fun i => (n:ℝ) * spin i)

theorem clockSplit (A : Patch) (w : History) (n : ℕ) :
    ChargeTurn.slope A w n = remainder A w n + n * shear A w n spin := by
  rw [split A w n (fun i => (n:ℝ) * spin i)]
  unfold remainder
  congr 1
  unfold shear
  dsimp only
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  simp only [← mul_sub,mul_assoc,← Finset.mul_sum]
  ring

/-- The exact material term after removing the common rotation. The
post-transient start may grow with refinement. Its contribution is kept. -/
def correction (A : Patch) (w : History) (m N : ℕ) :=
  (remainder A w (m+N+1) - remainder A w (m+1) +
    (m+1:ℝ) * (shear A w (m+N+1) spin - shear A w (m+1) spin)) / N

theorem aligned (a : Joint.Sample) (h : Uses a.p A w) (g : ℝ)
    (n : ℕ) (r : Ranging.Aligned a n) :
    g * Joint.material a =
      38 * g * (Ranging.unitLength n *
        ((Ranging.baseline a.p)^2 *
          (LightDeflection.Receiver.legTime 76 n / Ranging.rate)^2 / 4)) / initial A w *
        (shear A w (a.p.start+a.p.count+1) spin + correction A w a.p.start a.p.count) := by
  rw [weighted a h, Ranging.reducedMass a n r]
  congr 1
  unfold gap correction
  rw [clockSplit,clockSplit]
  push_cast
  have hn : (a.p.count : ℝ) ≠ 0 := by exact_mod_cast a.p.duration.ne'
  field_simp
  ring

end LightDeflection.ChargeReversal
