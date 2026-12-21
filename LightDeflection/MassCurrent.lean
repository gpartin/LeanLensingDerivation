import LightDeflection.MassRelease
import LightDeflection.MassResponse
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

def asState (q : Q) : LeanDirac.State CubicSite := ⟨q.psi,q.chi⟩

/-- One directed contribution per unit weight. Physical links carry their C19 weight. -/
def flow (q : Q) (i j : CubicSite) := LeanGauge.Matter.flux (asState q) ⟨i,j,1⟩
def charge (x y : Q) (i : CubicSite) := LeanGauge.Matter.charge (1/19) (asState x) (asState y) i

theorem still (v : Shape) (t s : ℝ) (i j : CubicSite) : flow (now v t s) i j = 0 := by
  simp [flow,LeanGauge.Matter.flux,LeanGauge.area,LeanDirac.wedge,LeanGauge.Matter.cross,
    Fin.sum_univ_succ,asState,now,Complex.mul_im]

theorem added (v : Shape) (d : Prior) (t s : ℝ) (i : CubicSite) (a : flatAt v i) :
    charge (before v d t s) (now v t s) i - charge (before v d 0 s) (now v 0 s) i =
      (d i s).im*t^2/(1/19) := by
  simp [charge,LeanGauge.Matter.charge,LeanGauge.Matter.cross,asState,before,now,
    Fin.sum_univ_succ,a.1,Complex.mul_im]
  ring

theorem flowArea (q : Q) (i j : CubicSite) :
    flow q i j = -(1/361) * ∑ k, (star (W q i k)*W q j k).im := by
  unfold flow LeanGauge.Matter.flux
  norm_num [LeanGauge.Matter.cross,LeanGauge.area,asState,W,LeanDirac.wedge,wedge,Fin.sum_univ_succ]

theorem nextArea (d : Prior) (t s : ℝ) {v : Shape} {i : CubicSite} (h : i ≠ 0)
    (a : flatAt v i) (hp : 0 ≤ pop s i) :
    W (probe v d t s 2) i =
      ![0,-(common t * ↑(rad s i)) * (phaseOut d t s i * (t:ℂ)),0] := by
  obtain ⟨p,q⟩ := released d t s h a hp
  have y : (probe v d t s 2).psi i 1 = 0 := by
    dsimp only [probe,evolve,advance,advanceRow,kickP]
    rw [(lapZero s t h a).2]
    simp [before,now,c3Add,c3ScaleReal,adj]
  funext k
  fin_cases k <;> simp [W,wedge,p,q,y]

def raw (d : Prior) (i j : CubicSite) (s t : ℝ) :=
  -(rad s i * rad s j / 361) * Complex.normSq (common t) *
    ((star (phaseOut d t s i)) * phaseOut d t s j).im

theorem rawCurrent (d : Prior) (t s : ℝ) {v : Shape} {i j : CubicSite}
    (hi : i ≠ 0) (hj : j ≠ 0) (a : flatAt v i) (b : flatAt v j)
    (p : 0 ≤ pop s i) (q : 0 ≤ pop s j) :
    flow (probe v d t s 2) i j = t^2 * raw d i j s t := by
  rw [flowArea,nextArea d t s hi a p,nextArea d t s hj b q]
  simp [Fin.sum_univ_succ,raw,Complex.normSq_apply,Complex.mul_im,Complex.mul_re]
  ring

theorem rawZero (d : Prior) (i j : CubicSite) (s : ℝ) :
    raw d i j s 0 / S = reading d i j s := by
  have u : Complex.normSq (common 0) = 1 := by
    simpa [common] using LeanMetric.norm_unit LeanMetric.reference_rotors.1
  rw [raw,u,mul_one]
  simp [reading,skewPhase,phaseOut,Complex.mul_im]
  ring

theorem smallProbe (d : Prior) {v : Shape} {i j : CubicSite}
    (hi : i ≠ 0) (hj : j ≠ 0) (a : flatAt v i) (b : flatAt v j) :
    ∀ᶠ s : ℝ in 𝓝 0,
    Tendsto (fun t : ℝ => flow (probe v d t s 2) i j / (t^2*S))
      (𝓝[≠] 0) (𝓝 (reading d i j s)) := by
  have p (k : CubicSite) : ∀ᶠ s : ℝ in 𝓝 0, 0 < pop s k := by
    have h : ContinuousAt (fun s => pop s k) 0 := by
      unfold pop population radius w
      fun_prop (disch := norm_num)
    apply h.eventually
    exact lt_mem_nhds (by simpa [pop,population,radius,K] using background_interior.1)
  filter_upwards [p i,p j] with s pi pj
  have c : Continuous (fun t => raw d i j s t / S) := by
    simp only [raw,common,Complex.normSq_apply,phaseOut]
    fun_prop
  rw [← rawZero]
  apply ((c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne : t ≠ 0 := ht
  rw [rawCurrent d t s hi hj a b pi.le pj.le]
  field_simp [positiveS.ne']
end LightDeflection.Matter
