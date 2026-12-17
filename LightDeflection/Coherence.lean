import LightDeflection.Variation
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2
def matter2 (i : CubicSite) (s : ℝ) := (history s 2).psi i 2
def reg2 (i : CubicSite) (s : ℝ) := (history s 2).chi i 2

def overlap (i j : CubicSite) (s : ℝ) := dotR (matter2 i s) (matter2 j s)
def load2 (i : CubicSite) (s : ℝ) :=
  Complex.normSq (matter2 i s) + Complex.normSq (reg2 i s)

def pairWork (p r u v : ℂ) :=
  2 + (3*dotR p u + dotR p v)/361 +
    (Complex.normSq p + Complex.normSq r)*(Complex.normSq u + dotR u v)/361^2
def response2 (i m h : CubicSite) (s : ℝ) :=
  pairWork (matter2 i s) (reg2 i s) (matter2 m s) (matter2 h s)

theorem normMatter (i : CubicSite) :
    (fun s => Complex.normSq (matter2 i s)) =ᶠ[𝓝 0] fun s => pop s i := by
  filter_upwards [environment] with s hs
  rw [Complex.normSq_eq_norm_sq]
  exact (hs.2 2 i).2

theorem normReg (i : CubicSite) :
    (fun s => Complex.normSq (reg2 i s)) =ᶠ[𝓝 0] fun s => rad s i ^ 2 := by
  filter_upwards [environment] with s hs
  rw [Complex.normSq_eq_norm_sq,reg2,(hs.2 2 i).1]

theorem baseline (i : CubicSite) :
    Complex.normSq (matter2 i 0) = bath ∧ Complex.normSq (reg2 i 0) = χref^2 := by
  constructor
  · exact (normMatter i).self_of_nhds.trans (by simp [pop,population,radius,K])
  · exact (normReg i).self_of_nhds.trans (by simp [rad,radius])

theorem sameMatter (i j : CubicSite) : matter2 i 0 = matter2 j 0 := by
  simp [matter2,history,bodyHistory,V37WeakSourceBalance.rotatingLayers,population,radius]

theorem overlapZero (i j : CubicSite) : overlap i j 0 = bath := by
  rw [overlap,sameMatter j i,← (baseline i).1]
  simp [dotR,Complex.mul_re,Complex.normSq_apply]

def P1 (i : CubicSite) := 2*χref*Stage2.slope*c19SliceKernel i
def R1 (i : CubicSite) := -2*χref*c19SliceKernel i

theorem regRate (i : CubicSite) : HasDerivAt (fun s => Complex.normSq (reg2 i s)) (R1 i) 0 := by
  apply HasDerivAt.congr_of_eventuallyEq _ (normReg i)
  have dr := (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel i)).const_sub χref)
  convert dr.pow 2 using 1
  · funext s; rfl
  · simp [R1]

theorem matterRate (i : CubicSite) (hi : i ≠ 0) :
    HasDerivAt (fun s => Complex.normSq (matter2 i s)) (P1 i) 0 := by
  apply HasDerivAt.congr_of_eventuallyEq _ (normMatter i)
  have dr := (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel i)).const_sub χref)
  have dw := ((((dr.pow 2).sub_const (19^2)).pow 5).const_mul 3).div_const (19^8)
  have eq : (fun s => pop s i) = fun s => K-w (rad s i ^ 2) := by
    funext s
    rw [pop,population,show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i]
    simp [hi,rad]
  rw [eq]
  convert dw.const_sub K using 1
  · funext s; rfl
  · simp only [P1,Stage2.slope,Pi.pow_apply,zero_mul,sub_zero]
    ring

/-- At zero strength the two complex phases agree. The squared norm of
their difference has vanishing derivative, even when their phase rates differ. -/
theorem overlapRate (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) :
    HasDerivAt (overlap i j) ((P1 i+P1 j)/2) 0 := by
  let f := fun s => Complex.normSq (matter2 i s - matter2 j s)
  have dif : DifferentiableAt ℝ f 0 := by
    have h (l) : DifferentiableAt ℝ (matter2 l) 0 := (orbitSmooth 2).2 l 2
    simp only [f,Complex.normSq_apply]
    fun_prop
  have low : IsLocalMin f 0 := by
    filter_upwards with s
    simp only [f,sameMatter i j,sub_self,map_zero]
    exact Complex.normSq_nonneg _
  have z : HasDerivAt f 0 0 := by
    have hd := dif.hasDerivAt
    rw [low.hasDerivAt_eq_zero hd] at hd
    exact hd
  have h := (((matterRate i hi).add (matterRate j hj)).sub z).div_const 2
  rw [sub_zero] at h
  apply HasDerivAt.congr_of_eventuallyEq h
  filter_upwards with s
  simp [overlap,dotR,f,Complex.normSq_apply,Complex.mul_re]
  ring

def ambientWork := 2 + 4*bath/361 + (bath+χref^2)*(2*bath)/361^2

theorem workBase (i m h : CubicSite) : response2 i m h 0 = ambientWork := by
  change 2+(3*overlap i m 0+overlap i h 0)/361 +
    (Complex.normSq (matter2 i 0)+Complex.normSq (reg2 i 0))*
    (Complex.normSq (matter2 m 0)+overlap m h 0)/361^2 = _
  rw [overlapZero,overlapZero,overlapZero,(baseline i).1,(baseline i).2,(baseline m).1,ambientWork]
  ring

def workRate (i m h : CubicSite) :=
  (3*((P1 i+P1 m)/2)+(P1 i+P1 h)/2)/361 +
    ((P1 i+R1 i)*(2*bath)+(bath+χref^2)*(P1 m+(P1 m+P1 h)/2))/361^2

theorem workDerivative (i m h : CubicSite) (hi : i ≠ 0) (hm : m ≠ 0) (hh : h ≠ 0) :
    HasDerivAt (response2 i m h) (workRate i m h) 0 := by
  have a := (((overlapRate i m hi hm).const_mul 3).add (overlapRate i h hi hh)).div_const 361
  have b := (((matterRate i hi).add (regRate i)).mul
    ((matterRate m hm).add (overlapRate m h hm hh))).div_const (361^2)
  have d := (a.const_add 2).add b
  simp only [Pi.add_apply,overlapZero,(baseline i).1,(baseline i).2,(baseline m).1,← two_mul] at d
  exact d

end LightDeflection.Dynamic
