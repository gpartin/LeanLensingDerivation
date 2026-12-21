import LightDeflection.FrontFloor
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

theorem contact (a : Launch) (e : ℝ) (F : Patch) (c : ℤ) {s : ℝ}
    (hb : Bath (Stage2.history s)) (m : ℕ) (i : CubicSite)
    (pos : depth i = c + 2*((m:ℤ)+1)) (hit : (back^[m+1]) i ∈ F) :
    let q := packet a e F c s
    13 ≤ ‖(q (m+2)).chi i 2‖ ∧
    (1/3000:ℝ)^(m+1)*|a.amp| ≤ size (q (m+2)) i := by
  let q := packet a e F c s

  have reg (k : ℕ) (l : CubicSite) (d : depth l = c+2*((k:ℤ)+1))
      (t : (back^[k]) (back l) ∈ F) : 13 ≤ ‖(q (k+2)).chi l 2‖ := by
    have u := (spot a e F c hb k (back l) (by rw [retreat]; omega) t).1.small
    have p := (atTip a e F c hb k l d).regulator
    have g := norm_sub_norm_le ((Stage2.history s (k+2)).chi l 2) ((q (k+2)).chi l 2)
    rw [norm_sub_rev,show (q (k+2)).chi l 2 - _ = _ from p,norm_mul,gainNorm] at g
    linarith only [u,g,(hb.radius (k+2) l).1,(hb.radius (k+1) (back l)).2,
      norm_sub_le ((q (k+1)).chi (back l) 2) ((Stage2.history s (k+1)).chi (back l) 2)]
  induction m generalizing i with
  | zero =>
    change back i ∈ F at hit
    have d : depth (back i) = c := by rw [retreat]; omega
    have eq : same (q 1) (beam a e 1) (back i) := by
      simp [same,q,packet,cross,source,evolve,LightDeflection.Dynamic.join,prepared,d,hit]
      rfl
    have u := (atTip a e F c hb 0 i pos).chi
    have g : W (q 1) (back i) 1 = 0 := by
      rw [W,eq.1,eq.2]
      exact (launchData a e (back i)).2.2
    have z := (launchData a e (back i)).1
    have v : ‖(beam a e 1).chi (back i) 0‖ = |a.amp| := by
      rw [← Real.sqrt_sq (norm_nonneg _),← Complex.normSq_eq_norm_sq,z,Real.sqrt_sq_eq_abs]
    refine ⟨reg 0 i pos hit,?_⟩
    change (1/3000:ℝ)^1*|a.amp| ≤ ‖(q 2).chi i 0‖ + ‖(q 2).psi i 0‖
    change (q 2).chi i 0 = Dynamic.gain*((q 1).chi (back i) 0 + _*W (q 1) (back i) 1 /361) at u
    rw [u,g,mul_zero,zero_div,add_zero,eq.2,norm_mul,gainNorm,v,pow_one]
    linarith [abs_nonneg a.amp,norm_nonneg ((q 2).psi i 0)]
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hit
    have d : depth (back i) = c + 2*((m:ℤ)+1) := by rw [retreat]; omega
    have t := ih (back i) d hit
    have h := (spot a e F c hb (m+1) (back i) (by omega) hit).1
    have p := inverseStep hb (atTip a e F c hb (m+1) i pos) h t.1
    refine ⟨reg (m+1) i pos hit,?_⟩
    rw [pow_succ]
    linarith only [t.2,p]

end LightDeflection.Receiver
