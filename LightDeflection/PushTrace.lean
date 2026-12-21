import LightDeflection.PushTip
import LightDeflection.PushDose
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

theorem tipProjection (z : ℂ) (u v : ℝ) (n : ℕ) (h : Complex.normSq z = 1) :
    (star (z^(n+2) * (u:ℂ)) * ((2/361:ℂ)^(n+1)*(z^2 * (v:ℂ)))).im =
      -(2/361:ℝ)^(n+1)*u*v*(z^n).im := by
  have p : star z * z = 1 := by
    change starRingEnd ℂ _ * _ = _
    rw [← Complex.normSq_eq_conj_mul_self,h]
    simp
  have e : star (z^(n+2) * (u:ℂ)) * ((2/361:ℂ)^(n+1)*(z^2 * (v:ℂ))) =
      ((star z * z)^2)*star (z^n) * (↑((2/361:ℝ)^(n+1)*u*v):ℂ) := by
    rw [pow_add,star_mul,star_mul,star_pow z 2,show star (u:ℂ) = ↑u by simp]
    push_cast
    ring
  rw [e,p]
  simp only [one_pow,one_mul,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.star_def,Complex.conj_im,mul_zero,zero_add]
  ring

theorem tipRead {y r z b : Q} (i : CubicSite) (hy : same y r i) (hr : axial r i) :
    regulatorQ y z i - regulatorQ r b i =
      (star (r.chi i 2) * (z.chi i 2 - b.chi i 2)).im / (1/19) := by
  simp [regulatorQ,torque,Fin.sum_univ_succ,hy.2,hr.1,hr.2.1,Complex.mul_im]
  ring

theorem pairFront {i j : CubicSite} (e : Link i j) (x : Shape) (a : ℝ) {s : ℝ}
    (h : Bath (history s)) :
    frontAt (launchPair {i,j} x a s) (history s) i 0 := by
  have d : depth j = depth i := by
    rw [← e.near,stepDepth]
    norm_num [c19Coord]
  intro k hk
  change depth i < depth k at hk
  have out : k ∉ ({i,j} : Patch) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl) <;> omega
  exact ⟨⟨rfl,rfl⟩,offPair _ _ _ h k out⟩

theorem farTrace {i j : CubicSite} (e : Link i j) (x : Shape) (a : ℝ) {s : ℝ}
    (h : Bath (history s)) (n : ℕ) :
    let q := launchPair {i,j} x a s
    let b := history s
    let l := nose i (n+1)
    excess q b (n+2) l = 0 ∧
    cloudExcess q b (n+2) l =
      -(2/361:ℝ)^(n+1)*rad s l*supplement i s*(LeanMetric.alpha^n).im / (1/19) := by
  intro q b l
  have d : Dressed q b {i,j} := pairDressed _ _ _ h
  have f : frontAt q b i 0 := pairFront e x a h
  have edge := frontAll d.body h f n l (by rw [show l = _ from nextNose i n,leadDepth]; omega)
  have row : (q 2).chi i 2 - (b 2).chi i 2 = LeanMetric.alpha^2 * ↑(supplement i s) := by
    have c := (followPair {i,j} x a h i).2
    unfold q b
    rw [c,clockMatch]
    simp [axialC]
    ring
  constructor
  · have z : excess q b (n+1) l = 0 := by
      simp [excess,charge,LeanGauge.Matter.charge,asState,edge.1.1,edge.2.1,b]
    have no (k) : flow (q (n+2)) l k = 0 := by
      rw [flowArea,axialArea (toAxial edge.2 (h.axis _ _))]
      simp
    simpa [z,no] using excessStep d (n+1) l
  · have c := frontAmplitude d.body h f (n+1)
    rw [row] at c
    rw [cloudExcess,tipRead l edge.2 (h.axis _ _),c]
    change (star ((history s (n+2)).chi l 2) * _).im / _ = _
    rw [clockMatch,axialC,tipProjection _ _ _ _ (LeanMetric.norm_unit LeanMetric.reference_rotors.1)]

end LightDeflection.Matter
