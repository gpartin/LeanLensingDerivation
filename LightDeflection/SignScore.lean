import LightDeflection.SignStation
noncomputable section
namespace LightDeflection.Interference
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance LeanMetric
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming LightDeflection.PulseSpeed LightDeflection.Receiver
open LightDeflection.Marker LightDeflection.MaxwellReuse
set_option maxHeartbeats 1200000

/-- The bare direct spring. Both the local well and the reference
frequency correction go into the local term. -/
def spring (x : Q) (i : CubicSite) :=
  Dynamic.gain * bonds i (fun j => x.chi j 0)

def localPart (n : ℕ) (x : Q) (i : CubicSite) :=
  (2-(spin n + star (spin n)))*x.chi i 0 + (Wave.tick:ℂ)^2 * onC x i 0

def area (x : Q) (i : CubicSite) :=
  -Dynamic.gain * bonds i (fun j => adj (x.psi i) (W x j) 0 / 361)

theorem driveSplit (n : ℕ) (x : Q) (i : CubicSite) :
    Marker.drive n x i = spring x i + area x i + localPart n x i := by
  have b : bonds i (fun j => pullC x i j 0) =
      bonds i (fun j => x.chi j 0) - bonds i (fun j => adj (x.psi i) (W x j) 0 / 361) := by
    rw [bonds,bonds,bonds,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [pullC]
    ring
  rw [Marker.drive,residualKick,b,spring,area,localPart,Dynamic.gain]
  ring

/-- The same force readout, on the forward run or on the difference
between launches. -/
def observed (n m : ℕ) (pairedRun : Bool) (f : Q → CubicSite → ℂ) (j : ℕ) :=
  let i := (testShot 76 n).station m
  f (sample n false 0 (j+1)) i -
    if pairedRun then f (sample n true 0 (j+1)) i else 0

def term (n m : ℕ) (r : Bool) (f : Q → CubicSite → ℂ) (j : ℕ) :=
  Marker.coefficient n (76*n) j * observed n m r f j

def total (n m : ℕ) (r : Bool) (f : Q → CubicSite → ℂ) :=
  ∑ j ∈ Finset.range (76*n), term n m r f j

theorem decomposition (n m : ℕ) (r : Bool) :
    total n m r (Marker.drive n) =
    total n m r spring + total n m r area + total n m r (localPart n) := by
  simp only [total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases r <;> simp only [term,observed,driveSplit,ite_true,Bool.false_eq_true,ite_false] <;> ring

def crossPower (u v : ℂ) := 2 * dotR u v

theorem addPower (u v : ℂ) : Complex.normSq (u+v) =
    Complex.normSq u + Complex.normSq v + crossPower u v := by
  simp [crossPower,dotR,Complex.normSq_apply,Complex.mul_re]
  ring

/-- Positive terms amplify and negative terms reduce the accumulated squared response. -/
def stepScore (v : ℕ → ℂ) (j : ℕ) :=
  Complex.normSq (v j) + crossPower (v j) (∑ l ∈ Finset.range j, v l)

theorem timePower (v : ℕ → ℂ) (N : ℕ) :
    Complex.normSq (∑ j ∈ Finset.range N, v j) = ∑ j ∈ Finset.range N, stepScore v j := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,add_comm _ (v k),addPower,ih,stepScore]
    ring

def netScore (n m : ℕ) (r : Bool) :=
  let b := total n m r spring
  let a := total n m r area
  let l := total n m r (localPart n)
  (∑ j ∈ Finset.range (76*n), stepScore (term n m r spring) j) +
  (∑ j ∈ Finset.range (76*n), stepScore (term n m r area) j) + crossPower b a +
  (∑ j ∈ Finset.range (76*n), stepScore (term n m r (localPart n)) j) + crossPower (b+a) l

theorem scoreEq (n m : ℕ) (r : Bool) :
    Complex.normSq (total n m r (Marker.drive n)) = netScore n m r := by
  rw [decomposition,addPower,addPower]
  simp only [netScore,total,timePower]

theorem forwardScore (n m : ℕ) (hm : 0 < m) :
    Complex.normSq (residue n m false 0) = netScore n m false := by
  rw [onlyForces _ _ _ _ hm,weightLaw,← scoreEq]
  simp only [total,term,observed,inputs,Bool.false_eq_true,ite_false,sub_zero]

theorem differenceScore (n m : ℕ) (hm : 0 < m) :
    Complex.normSq (Marker.lateSum n m 0) = netScore n m true := by
  rw [← lateForce _ _ _ hm,Marker.paired _ _ _ hm,weightLaw,← scoreEq]
  simp only [total,term,observed,Marker.delta,inputs,ite_true]

theorem transmission (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    (p : sustained (fun n => netScore n (m n) false))
    (f : ∀ᶠ n in atTop, (max 0 (other n (76*n) (2*m n : ℕ)) - commonFlow n (2*m n)) /
      feedIn n < Marker.transfer n (2*m n)) :
    sustained (fun n => afterAt 76 n (m n)) ∧
    ∀ᶠ n in atTop, passes 76 n (2*m n) := by
  refine stationTest m r ?_ f
  obtain ⟨a,ha,t⟩ := p
  refine ⟨a,ha,?_⟩
  filter_upwards [t,eventually_gt_atTop 0] with n h hn
  rw [forwardScore n _ (hn.trans_le (r n).1)]
  exact h


def frontPart (n m : ℕ) :=
  Marker.coefficient n (76*n) m * (8 * firstChi n m)

def unresolved (n k : ℕ) :=
  Marker.coefficient n (76*n) (k+1) * (Dynamic.gain * farInput n k) +
  ∑ j ∈ Finset.Ico (k+2) (76*n), Marker.coefficient n (76*n) j * Marker.delta n (k+1) 0 j

theorem separateFront (n k : ℕ) (h : k+1 ≤ 2*n) :
    Marker.lateSum n (k+1) 0 = frontPart n (k+1) + unresolved n k := by
  rw [Marker.lateSum,Finset.sum_eq_sum_Ico_succ_bot (by omega : k+1 < 76*n),
    stationStart n k h,mul_add,add_assoc]
  rfl

theorem frontSmall (n m : ℕ) :
    ‖frontPart n m‖ ≤ 1216 * ((n:ℝ) * leadingGap n 0 m) := by
  have a : ‖Marker.coefficient n (76*n) m‖ ≤ 152*(n:ℝ) := by
    apply (coefficientBound _ _ _).trans
    have t : ((76*n-m:ℕ):ℝ) ≤ ((76*n:ℕ):ℝ) := by exact_mod_cast Nat.sub_le (76*n) m
    push_cast at t
    linarith
  have b : ‖firstChi n m‖ ≤ leadingGap n 0 m :=
    le_add_of_nonneg_right (norm_nonneg (firstPsi n m))
  rw [frontPart,norm_mul,norm_mul,show ‖(8:ℂ)‖=8 by norm_num]
  exact (mul_le_mul a (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 8))
    (by positivity) (by positivity)).trans_eq (by ring)

theorem frontVanish (m : ℕ → ℕ) (r : ∀ n, n ≤ m n) :
    Tendsto (fun n => frontPart n (m n)) atTop (𝓝 0) := by
  have t := (fading m r (s := 0) environment.self_of_nhds.1).const_mul 1216
  rw [mul_zero] at t
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => frontSmall n (m n)) t)

theorem remainderError (d : ℕ) (hd : d = 1 ∨ d = 2) :
    Tendsto (fun n => Marker.lateSum n (d*n) 0 - unresolved n (d*n-1))
      atTop (𝓝 0) := by
  have r (n) : n ≤ d*n := by rcases hd with rfl|rfl <;> omega
  apply (frontVanish _ r).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have t := separateFront n (d*n-1) (by rcases hd with rfl|rfl <;> omega)
  rw [Nat.sub_add_cancel (by have := r n;omega : 1 ≤ d*n)] at t
  rw [t,add_sub_cancel_right]

theorem gainCriterion (d : ℕ) (hd : d = 1 ∨ d = 2) :
    Tendsto (fun n => directionalGain n (d*n) 0) atTop (𝓝 0) ↔
    Tendsto (fun n => unresolved n (d*n-1)) atTop (𝓝 0) := by
  rw [Marker.calibrated d hd 0 0,mul_zero]
  have e := remainderError d hd
  have vanish (v : ℕ → ℂ) :
      Tendsto (fun n => Complex.normSq (v n)) atTop (𝓝 0) ↔ Tendsto v atTop (𝓝 0) := by
    constructor
    · intro t
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]
        using t.sqrt
    · intro t
      simpa only [Complex.normSq_eq_norm_sq,norm_zero,zero_pow (by decide : 2 ≠ 0)]
        using t.norm.pow 2
  rw [vanish]
  constructor
  · intro t
    simpa only [Pi.sub_def,sub_sub_cancel,sub_zero] using t.sub e
  · intro t
    simpa only [Pi.add_def,sub_add_cancel,add_zero] using e.add t

end LightDeflection.Interference
