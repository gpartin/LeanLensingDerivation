import LightDeflection.MixedOnset
import LightDeflection.EmptyProfile
noncomputable section
namespace LightDeflection.CoreOnset
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.MetricTransfer LightDeflection.MixedOnset
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 320000


/-- The launch has only transverse matter above the axial bath initially.
Use the packet's transverse intensity and the regulator density deficit
relative to the point history at the *same* strength. -/
def marker (A : Patch) (w : History) (matter : Bool) (s : ℝ) (i : CubicSite) :=
  if matter then Complex.normSq ((MixedOnset.packet A w s 2).psi i 0)
  else density ((history s 2).chi i) - density ((MixedOnset.packet A w s 2).chi i)

variable {A : Patch} {w : History} {i : CubicSite}

theorem smooth (A : Patch) (w : History) (m : Bool) (i : CubicSite) :
    DifferentiableAt ℝ (fun s => marker A w m s i) 0 := by
  obtain ⟨hc,hp⟩ := launchRegular A w 2
  cases m
  · exact (densitySmooth (x:=fun s => (history s 2).chi i) ((orbitSmooth 2).1 i)).sub
      (densitySmooth (x:=fun s => (MixedOnset.packet A w s 2).chi i) (hc i))
  · have d := hp i 0
    simp only [marker,ite_true,Complex.normSq_apply]
    fun_prop

theorem support (A : Patch) (w : History) (m : Bool) {s : ℝ} (h : Bath (history s))
    (hi : i ∉ expand A) : marker A w m s i = 0 := by
  have b := valid A w h
  obtain ⟨u,v⟩ := (footprint b.body b.background b.support 1 i hi).2
  have a := (gravityAxial s 2 i).2.2.1
  cases m <;> simp [marker,u,v,a]

def top (f : Shape) (j : CubicSite) := ∀ i, i ≠ j → f i < f j

/-- A strict finite gap protects the actual maximizing lattice site
even when the signed charge center has already shifted. -/
theorem fixedPeak (m : Bool) (j : CubicSite)
    (pos : 0 < marker A w m 0 j)
    (gap : ∀ i ∈ expand A, i ≠ j → marker A w m 0 i < marker A w m 0 j) :
    ∀ᶠ s : ℝ in 𝓝 0, top (marker A w m s) j := by
  have d (k) := (smooth A w m k).continuousAt
  have all : ∀ᶠ s : ℝ in 𝓝 0, ∀ i ∈ expand A, i ≠ j →
      marker A w m s i < marker A w m s j := by
    apply (eventually_all_finset _).mpr
    intro i hi
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    filter_upwards [(d i).eventually_lt (d j) (gap i hi e)] with s hs _
    exact hs
  filter_upwards [all,environment,(d j).eventually (lt_mem_nhds pos)] with s hs h hp
  intro i ne
  by_cases hi : i ∈ expand A
  · exact hs i hi ne
  · rw [support A w m h.1 hi]
    exact hp


theorem rowPair {x y X Y : Q} {p q : ℝ}
    (a : W y = W Y) (b : y.chi i = Y.chi i)
    (c : x.psi i 0 = X.psi i 0) (d : y.psi i 0 = Y.psi i 0)
    (e : density (y.psi i) = density (Y.psi i) + (p-q)) :
    (advance (1/19) x y).psi i 0 =
    (advance (1/19) X Y).psi i 0 - ↑(p/361-q/361)*Y.psi i 0 := by
  unfold advance
  rw [a]
  simp only [advanceRow,kickP,c3Add,c3ScaleReal,b,c,d,e]
  push_cast
  ring

/-- Exact first transverse row at any interior site. The only changing
input is the local axial population. The neighboring area field is fixed
even at the original patch boundary. -/
theorem row (p : polar (w 1)) (hi : i ∈ A) :
    ∀ᶠ s : ℝ in 𝓝 0, (MixedOnset.packet A w s 2).psi i 0 =
      (MixedOnset.packet A w 0 2).psi i 0 -
      ↑(extra s i - extra 0 i) * (w 1).psi i 0 := by
  let y := fun s => MixedOnset.packet A w s 1
  let x := fun s => MixedOnset.packet A w s 0
  have eq (s : ℝ) : W (y s) = W (y 0) := by
    funext k
    exact (firstArea p A s k).trans (firstArea p A 0 k).symm
  have val (s : ℝ) : (y s).psi i = ![(w 1).psi i 0,(w 1).psi i 1,(history s 1).psi i 2] ∧
      (y s).chi i = (w 1).chi i ∧ (x s).psi i 0 = (w 0).psi i 0 := by
    simp [x,y,MixedOnset.packet,insertWave,mixed,splice,evolve,retain,hi]
  filter_upwards [environment] with s hs
  have popEq (t : ℝ) (h : ‖(history t 1).psi i 2‖ ^ 2 = pop t i) :
      Complex.normSq ((history t 1).psi i 2) = pop t i := by
    rw [Complex.normSq_eq_norm_sq,h]
  change (advance (1/19) (x s) (y s)).psi i 0 =
    (advance (1/19) (x 0) (y 0)).psi i 0 - _
  have dens (t : ℝ) (h : ‖(history t 1).psi i 2‖ ^ 2 = pop t i) :
      density ((y t).psi i) = density ((w 1).psi i) + pop t i := by
    rw [(val t).1]
    simp [density,Fin.sum_univ_three,popEq t h,(p i).2.1]
  have base (t : ℝ) : (y t).psi i 0 = (w 1).psi i 0 := by rw [(val t).1]; rfl
  have delta : density ((y s).psi i) = density ((y 0).psi i) + (pop s i - pop 0 i) := by
    rw [dens s (hs.2 1 i).2,dens 0 (environment.self_of_nhds.2 1 i).2]
    abel
  have g := rowPair (x:=x s) (X:=x 0) (eq s) ((val s).2.1.trans (val 0).2.1.symm)
    ((val s).2.2.trans (val 0).2.2.symm) ((base s).trans (base 0).symm) delta
  rw [base 0] at g
  exact g

/-- The intensity response depends on the real overlap, whereas
the signed link current uses the imaginary overlap. -/
def overlap (A : Patch) (w : History) (i : CubicSite) :=
  (star ((MixedOnset.packet A w 0 2).psi i 0) * (w 1).psi i 0).re

theorem localSlope (p : polar (w 1)) (hi : i ∈ A) :
    HasDerivAt (fun s => marker A w true s i)
      (-2 * overlap A w i * (Modes.matterSlope i / 361)) 0 := by
  let v := (w 1).psi i 0
  let z := (MixedOnset.packet A w 0 2).psi i 0
  let d := fun s => extra s i - extra 0 i
  have h : HasDerivAt d (Modes.matterSlope i / 361) 0 := (extraSlope i).sub_const _
  have h0 : d 0 = 0 := sub_self _
  have calcRow := (((h.mul_const v.re).const_sub z.re).pow 2).add
    (((h.mul_const v.im).const_sub z.im).pow 2)
  have out : HasDerivAt (fun s => (z.re - d s * v.re)^2 + (z.im - d s * v.im)^2)
      (-2 * overlap A w i * (Modes.matterSlope i / 361)) 0 := by
    convert calcRow using 1
    simp [h0,overlap,z,v]
    ring
  apply out.congr_of_eventuallyEq
  filter_upwards [row p hi] with s e
  simp [marker,e,Complex.normSq_apply,d,v,z,pow_two]

def moment (D : Patch) (f : Shape) (b : ℤ) :=
  ∑ i ∈ D, ((b:ℝ) - lateral i) / 2 * f i

def center (D : Patch) (f : Shape) (b : ℤ) :=
  moment D f b / ∑ i ∈ D, f i

theorem falls {f : ℝ → ℝ} (d : DifferentiableAt ℝ f 0) (z : f 0 = 0)
    (n : deriv f 0 < 0) : ∀ᶠ s : ℝ in 𝓝[>] 0, f s < 0 := by
  filter_upwards [d.hasDerivAt.tendsto_slope_zero_right.eventually (gt_mem_nhds n),
    self_mem_nhdsWithin] with s h hs
  change s⁻¹ * (f (0+s) - f 0) < 0 at h
  rw [zero_add,z,sub_zero] at h
  exact neg_of_mul_neg_right h (inv_nonneg.mpr (show 0 < s from hs).le)

/-- Use the existing off-pole harmonic certificate on an arbitrary
observable, with no fitted potential. -/
theorem bound {f : ℝ → ℝ} (d : DifferentiableAt ℝ f 0) (z : f 0 = 0)
    {b : ℤ} (hb : 0 < b) (E : Patch)
    (inside : ∀ i ∈ E, lateral i < b ∧ i ≠ 0) (c t : Shape)
    (upper : ∀ i ∈ E, c i ≤ 0) (strict : ∃ i ∈ E, c i < 0)
    (estimate : deriv f 0 ≤ ∑ i ∈ E, (c i * greenDiff b i +
      t i * radialLaplacian infiniteGeometry (greenDiff b) i)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, f s < 0 :=
  falls d z (MixedOnset.negative hb E inside c t upper strict estimate)

theorem centerOut (m : Bool) (b : ℤ)
    (pos : 0 < ∑ i ∈ expand A, marker A w m 0 i)
    (zero : moment (expand A) (marker A w m 0) b = 0)
    (neg : deriv (fun s => moment (expand A) (marker A w m s) b) 0 < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, center (expand A) (marker A w m s) b <
      center (expand A) (marker A w m 0) b := by
  have mass : DifferentiableAt ℝ (fun s => ∑ i ∈ expand A, marker A w m s i) 0 :=
    (HasDerivAt.fun_sum (fun i _ => (smooth A w m i).hasDerivAt)).differentiableAt
  have num : DifferentiableAt ℝ (fun s => moment (expand A) (marker A w m s) b) 0 := by
    unfold moment
    exact (HasDerivAt.fun_sum (fun i _ =>
      ((smooth A w m i).hasDerivAt.const_mul (((b:ℝ) - lateral i) / 2)))).differentiableAt
  filter_upwards [falls num zero neg,
    (mass.continuousAt.eventually (lt_mem_nhds pos)).filter_mono nhdsWithin_le_nhds]
    with s hn hp
  unfold center
  rw [zero,zero_div]
  exact div_neg_of_neg_of_pos hn hp

attribute [local irreducible] marker overlap

theorem decrease {f : ℝ → ℝ} {v : ℝ} (d : HasDerivAt f v 0) (n : v < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, f s < f 0 := by
  have a := d.sub_const (f 0)
  filter_upwards [falls a.differentiableAt (sub_self _) (by rw [a.deriv]; exact n)] with s hs
  exact sub_neg.mp hs

/-- Local intensity drops on either flank when the real overlap
is positive. This test does not contain a charge or a current. -/
theorem dimmer (p : polar (w 1)) (hi : i ∈ A) (nz : i ≠ 0)
    (h : 0 < overlap A w i) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, marker A w true s i < marker A w true 0 i := by
  apply decrease (localSlope p hi)
  have r : 0 < Modes.matterSlope i := by
    simp only [Modes.matterSlope,ite_eq_right nz,zero_div,mul_zero,add_zero,P1]
    exact mul_pos (by norm_num [Stage2.slope]) (EmptyFar.kernelPositive i)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) h)
    (div_pos r (by norm_num))

/-- A rigid shift along the sampled diagonal of a profile rising to
its peak on the left and falling on the right cannot dim both sides.
Only monotonicity on the two traversed intervals is required. -/
theorem noRigidShift {j : CubicSite} (p : polar (w 1))
    (hi : i ∈ A) (hj : j ∈ A) (ni : i ≠ 0) (nj : j ≠ 0)
    (pi : 0 < overlap A w i) (pj : 0 < overlap A w j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ (f : ℝ → ℝ) (x : ℝ), |x| ≤ 1 →
      MonotoneOn f (Set.Icc (-1) 0) → AntitoneOn f (Set.Icc 0 1) →
      f (-1) = marker A w true 0 i → f 1 = marker A w true 0 j →
      ¬ (f (-1-x) = marker A w true s i ∧ f (1-x) = marker A w true s j) := by
  filter_upwards [dimmer p hi ni pi,dimmer p hj nj pj] with s a b f x hx up down l r e
  obtain ⟨u,v⟩ := abs_le.mp hx
  rcases le_total x 0 with h|h
  · have t : f (-1) ≤ f (-1-x) := up (by constructor <;> norm_num)
      (by constructor <;> linarith only [u,v,h]) (by linarith only [h])
    rw [l,e.1] at t
    exact not_lt_of_ge t a
  · have t : f 1 ≤ f (1-x) := down (by constructor <;> linarith only [u,v,h])
      (by constructor <;> norm_num) (by linarith only [h])
    rw [r,e.2] at t
    exact not_lt_of_ge t b

end LightDeflection.CoreOnset
