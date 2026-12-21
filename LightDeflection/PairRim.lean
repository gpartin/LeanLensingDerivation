import LightDeflection.MarkerFlow
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

/-- Outside the occupied wave's leading layer both histories equal the bath. -/
theorem untouched (n k : ℕ) (rev : Bool) {s : ℝ} (hb : Bath (Stage2.history s))
    (i : CubicSite) (h : 2*(k:ℤ) < depth i) :
    same (sample n rev s k) (Stage2.history s k) i ∧
    same (sample n rev s (k+1)) (Stage2.history s (k+1)) i := by
  induction k generalizing i with
  | zero =>
    have h' : ¬ depth i ≤ 0 := by omega
    simp [sample,releaseWave,cross,evolve,same,Dynamic.join,h']
  | succ k ih =>
    obtain ⟨a,b⟩ := ih i (by omega)
    refine ⟨b,?_⟩
    rw [forced (sampleFree n rev s) k,forced hb.free k]
    apply locality _ a b
    intro d
    apply (ih (nb i d) ?_).2
    rw [stepDepth]
    have := (Dynamic.bounds d).1
    omega

theorem axialUpdate {q b : History} (hq : Stage1.FreelyEvolves Wave.tick q) (hb : Bath b)
    (k : ℕ) (i : CubicSite) (old : same (q k) (b k) i) (now : same (q (k+1)) (b (k+1)) i) :
    (q (k+2)).psi i 2 = (b (k+2)).psi i 2 ∧
    (q (k+2)).chi i 2 - (b (k+2)).chi i 2 =
      Dynamic.gain * (lap (b (k+1)).chi i 2 - lap (q (k+1)).chi i 2) := by
  obtain ⟨c,d,p,r⟩ := hb.axis (k+1) i
  rw [forced hq k,forced hb.free k]
  simp [advance,advanceRow,kickP,kickC,c3Add,c3ScaleReal,adj,old.1,old.2,
    now.1,now.2,c,d,p,r,Dynamic.gain]
  ring

theorem lapLimit {x y : CubicSite → C3} (i : CubicSite) (a : x i = y i)
    (ahead : ∀ d, 0 ≤ c19Coord 1 d + c19Coord 2 d → x (nb i d) = y (nb i d))
    (b : ∀ d, ‖x (nb i d) 2 - y (nb i d) 2‖ ≤ 35) :
    ‖lap y i 2 - lap x i 2‖ ≤ 9 * 35 := by
  have total : (∑ d : C19Neighbor, if c19Coord 1 d + c19Coord 2 d < 0 then c19Weight d else 0) =
      9 := by norm_num [c19Weight,c19Coord,C19Neighbor,Fin.sum_univ_succ]
  unfold lap scalarC19Laplacian
  rw [← Finset.sum_sub_distrib,← total,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d _
  have p : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
  simp only [a,← mul_sub,sub_sub_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg p]
  split
  · exact mul_le_mul_of_nonneg_left (b d) p
  · rename_i hh
    have q := ahead d (by omega)
    unfold nb at q
    rw [q,sub_self,norm_zero,mul_zero,zero_mul]

theorem seedBound (n : ℕ) (rev : Bool) {s : ℝ} (hb : Bath (Stage2.history s))
    (i : CubicSite) :
    ‖(sample n rev s 1).chi i 2 - (Stage2.history s 1).chi i 2‖ ≤ 35 := by
  by_cases h : depth i ≤ 0
  · have b : ‖(sample n rev s 1).chi i 2‖ ≤ 19 := by
      have t (x : ℝ) : Wave.carrier (mode exampleLaunch) x 2 = (↑(Real.sqrt 360):ℂ) := by
        apply Complex.ext <;> simp [Wave.carrier,mode,exampleLaunch,Wave.profile,Wave.tangent]
      simp only [sample,releaseWave,cross,evolve,Dynamic.join,h,ite_true,truncateWave,signalAt]
      split
      · rw [t,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      · norm_num [Dynamic.vacuum]
    exact (norm_sub_le _ _).trans (by linarith only [b,(hb.radius 1 i).2])
  · rw [(untouched n 0 rev hb i (by omega)).2.2,sub_self,norm_zero]
    norm_num

theorem rimRadius (n k : ℕ) (rev : Bool) {s : ℝ} (hb : Bath (Stage2.history s))
    (i : CubicSite) (h : 2*(k:ℤ) < depth i) :
    12 < ‖(sample n rev s (k+2)).chi i 2‖ ∧ ‖(sample n rev s (k+2)).chi i 2‖ < 18 := by
  have step (l : ℕ) (u : CubicSite) (z : 2*(l:ℤ) < depth u)
      (small : ∀ d, ‖(sample n rev s (l+1)).chi (nb u d) 2 -
        (Stage2.history s (l+1)).chi (nb u d) 2‖ ≤ 35) :
      12 < ‖(sample n rev s (l+2)).chi u 2‖ ∧ ‖(sample n rev s (l+2)).chi u 2‖ < 18 := by
    obtain ⟨a,b⟩ := untouched n l rev hb u z
    have e := (axialUpdate (sampleFree n rev s) hb l u a b).2
    have g : ‖(sample n rev s (l+2)).chi u 2 - (Stage2.history s (l+2)).chi u 2‖ < 2 := by
      rw [e,norm_mul,gainNorm]
      have al (d : C19Neighbor) (hd : 0 ≤ c19Coord 1 d + c19Coord 2 d) :=
        (untouched n l rev hb (nb u d) (by rw [stepDepth]; omega)).2.2
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (lapLimit u b.2 al small) (by norm_num))
        (by norm_num)
    have br := hb.radius (l+2) u
    have v := norm_sub_norm_le ((Stage2.history s (l+2)).chi u 2) ((sample n rev s (l+2)).chi u 2)
    rw [norm_sub_rev] at v
    constructor
    · linarith only [v,g,br.1]
    · linarith only [g,br.2,norm_sub_norm_le ((sample n rev s (l+2)).chi u 2)
        ((Stage2.history s (l+2)).chi u 2)]
  induction k generalizing i with
  | zero => exact step 0 i h (fun _ => seedBound n rev hb _)
  | succ k ih =>
    apply step _ i h
    intro d
    have u := ih (nb i d) (by rw [stepDepth]; have := (Dynamic.bounds d).1; omega)
    have v := norm_sub_le ((sample n rev s (k+2)).chi (nb i d) 2)
      ((Stage2.history s (k+2)).chi (nb i d) 2)
    linarith only [v,u.2,(hb.radius (k+2) (nb i d)).2]

end LightDeflection.Marker
