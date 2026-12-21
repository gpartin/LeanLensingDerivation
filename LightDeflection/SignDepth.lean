import LightDeflection.SignRotor
noncomputable section
namespace LightDeflection.Interference
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance LeanMetric
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming LightDeflection.PulseSpeed LightDeflection.Receiver
open LightDeflection.Marker LightDeflection.MaxwellReuse
set_option maxHeartbeats 1200000

def guard (n k : ℕ) (i : CubicSite) := ∀ r, |i r| + (k:ℤ) ≤ 79*(n:ℤ)

theorem withinGuard {n k : ℕ} {i : CubicSite} (h : guard n (k+1) i)
    (d : C19Neighbor) : guard n k (nb i d) := by
  intro r
  rw [stepAt]
  have b : ∀ (a : Fin 3) (j : C19Neighbor), |c19Coord a j| ≤ 1 := by decide
  have bd := b r d
  have hr := h r
  have := abs_add_le (i r) (c19Coord r d)
  omega

def alike (x : Q) (i j : CubicSite) := x.psi i = x.psi j ∧ x.chi i = x.chi j

theorem flatStep (x y : Q) (i j : CubicSite) (a : alike x i j) (b : alike y i j)
    (c : ∀ d, alike y (nb i d) (nb j d)) : alike (advance Wave.tick x y) i j := by
  have e (f : CubicSite → C3) (p : f i = f j)
      (r : ∀ d, f (nb i d) = f (nb j d)) : Dynamic.lap f i = Dynamic.lap f j := by
    funext l
    unfold Dynamic.lap scalarC19Laplacian
    apply Finset.sum_congr rfl
    intro d _
    unfold nb at r
    simp only [p,r d]
  have w {u v} (t : alike y u v) : W y u = W y v := by rw [W,W,t.1,t.2]
  simp only [alike,advance,a.1,a.2,b.1,b.2,e y.chi b.2 (fun d => (c d).2),
    e (W y) (w b) (fun d => w (c d)),and_self]

theorem sameColumn (n k : ℕ) (rev : Bool) (i j : CubicSite)
    (g : guard n k i) (h : guard n k j) (z : depth i = depth j) :
    alike (sample n rev 0 k) i j ∧ alike (sample n rev 0 (k+1)) i j := by
  induction k generalizing i j with
  | zero =>
    have gi := (inBox 76 n i).mpr (by intro r; have := g r;omega)
    have gj := (inBox 76 n j).mpr (by intro r; have := h r;omega)
    have base (l : ℕ) : alike (Dynamic.join 0 (truncateWave (signal n rev) (aperture 76 n) l)
        (Stage2.history 0 l)) i j := by
      have a := uniformControl l i
      have b := uniformControl l j
      simp [alike,Dynamic.join,z,truncateWave,gi,gj,signalAt,Marker.phase,a.1,a.2,b.1,b.2]
    exact ⟨base 0,base 1⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := ih i j (by intro r; have := g r; omega) (by intro r; have := h r; omega) z
    refine ⟨v,?_⟩
    rw [forced (sampleFree n rev 0) k]
    apply flatStep _ _ _ _ u v
    intro d
    exact (ih _ _ (withinGuard g d) (withinGuard h d) (by rw [stepDepth,stepDepth,z])).2

def site (n m : ℕ) := (testShot 76 n).station m

theorem siteDepth (n m : ℕ) : depth (site n m) = 2*(m:ℤ) := by
  rw [site,Shot.rangeLaw]
  change 0 + _ = _
  ring

theorem siteGuard (n k : ℕ) (h : k+1 ≤ 2*n) : guard n (k+2) (site n (k+1)) := by
  intro r
  change |nose 0 (k+1) r| + _ ≤ _
  rw [onAxis]
  rw [← le_sub_iff_add_le,abs_le]
  fin_cases r <;> simp <;> omega

theorem pointGuard (n k : ℕ) (h : k+1 ≤ 2*n) : guard n (k+1) (point k) := by
  intro r
  rw [← le_sub_iff_add_le,abs_le]
  fin_cases r <;> simp [point,axisCell] <;> omega

theorem stationAxes (n k : ℕ) (h : k+1 ≤ 2*n) :
    (sample n false 0 (k+2)).psi (site n (k+1)) 1 = 0 ∧
    (sample n false 0 (k+2)).psi (site n (k+1)) 2 = massAxis k := by
  have t := (stepTip (testShot 76 n) k).matter
  have p := (stationExact 76 n (k+1) (k+1) h (by omega)).1
  constructor
  · rw [forwardSample,site,p]
    exact (planarRun n (k+1+1) _).2
  · rw [forwardSample,site,t,massAxis,(ambient _ _).2,(ambient _ _).2]


theorem returnIdentity (n k : ℕ) :
    returning n k = star (massAxis k) *
      (massAxis k * firstChi n k - liveClock n k * firstPsi n k) / 361 := by
  rw [returning,wedgeLaw n k (s := 0) environment.self_of_nhds.1 _ (pointDepth k)]
  rfl

theorem alongStep (n k : ℕ) :
    firstChi n (k+1) = Dynamic.gain * (firstChi n k + returning n k) ∧
    firstPsi n (k+1) = -Dynamic.gain * star (clockAxis k) *
      areaDiff n 0 (k+2) (point k)/361 := by
  have t := diagonal n (k+1) (s := 0) environment.self_of_nhds.1 (point (k+1)) (pointDepth _)
  have eq : back (point (k+1)) = point k := backOdd k
  have a := uniformControl (k+2) (point (k+1))
  have b := uniformControl (k+2) (point k)
  rw [eq,show (Stage2.history 0 (k+1+1)).psi (point (k+1)) =
    (Stage2.history 0 (k+2)).psi (point k) from a.1.trans b.1.symm,
    show (Stage2.history 0 (k+1+1)).chi (point (k+1)) =
    (Stage2.history 0 (k+2)).chi (point k) from a.2.trans b.2.symm] at t
  exact ⟨t.1,t.2.1⟩

theorem coupledStep (n k : ℕ) :
    returning n (k+1) = Dynamic.gain * ((pop0:ℂ)^2/361 *
      (firstChi n k + returning n k) + rotation n k * returning n k) := by
  obtain ⟨a,b⟩ := alongStep n k
  rw [returnIdentity,mul_sub,← mul_assoc,massNorm,a,b,rotateP,star_mul]
  unfold returning rotation
  ring

theorem reinforces (n k : ℕ) :
    Complex.normSq (firstChi n k)/24 ≤ dotR (returning n k) (firstChi n k) := by
  induction k with
  | zero =>
    have p : firstPsi n 0 = 0 := by
      change matterDiff n 0 2 (axisCell 1) = 0
      rw [matterDiff,(firstTransfer n 0 _ (axisDepth 1)).2,sub_self]
    rw [returnIdentity,p,mul_zero,sub_zero,← mul_assoc,massNorm]
    suffices aux : ∀ z : ℂ, Complex.normSq z/24 ≤ dotR ((pop0:ℂ)^2*z/361) z from aux _
    intro z
    have r := mul_le_mul_of_nonneg_right popFloor (Complex.normSq_nonneg z)
    have e : dotR ((pop0:ℂ)^2*z/361) z = pop0^2/361 * Complex.normSq z := by
      simp [Complex.normSq_apply,dotR,Complex.mul_re,Complex.mul_im,pow_two]; ring
    rw [e]
    linarith only [r,Complex.normSq_nonneg z]
  | succ k ih =>
    rw [coupledStep,(alongStep n k).1]
    exact positiveStep _ _ _ (le_trans (div_nonneg (Complex.normSq_nonneg _) (by norm_num)) ih)
      (rotationDisk n k)

theorem jointPower (n k : ℕ) :
    (13/12:ℝ)*Complex.normSq (firstChi n k) + Complex.normSq (returning n k) ≤
      Complex.normSq (firstChi n k + returning n k) := by
  have e (x y : ℂ) : Complex.normSq (x+y) =
      Complex.normSq x + Complex.normSq y + 2*dotR y x := by
    simp [Complex.normSq_apply,dotR,Complex.mul_re]
    ring
  rw [e]
  linarith only [reinforces n k]

end LightDeflection.Interference
