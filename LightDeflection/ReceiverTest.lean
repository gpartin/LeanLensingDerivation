import LightDeflection.ModeReadout
import LightDeflection.Downstream
noncomputable section
namespace LightDeflection.MaxwellReuse
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseSpeed


/-- Fixed-pitch reference filter at a single downstream site. No assumption
that the locally sampled signal has a single spatial frequency. -/
def receiver (j : CubicSite) (s : ℝ) (d : C19Neighbor) : Trace where
  u n := alpha * star alpha^n * (lit (setup j) s n).chi (nb j d) 0
  v n := beta * star beta^n * (lit (setup j) s n).psi (nb j d) 0

theorem firstSamples (j : CubicSite) {s : ℝ} (hb : Bath (Stage2.history s))
    (d : C19Neighbor) (hd : 0 < rise d) :
    let q := receiver j s d
    q.u 1 = 0 ∧ q.v 1 = 0 ∧ q.u 2 ≠ 0 ∧ q.v 2 = 0 := by
  have k : Starting (lit (setup j) s) j s ((beam exampleLaunch pivot 1).chi j 0) :=
    initial exampleLaunch pivot (tandemTip j) s
  have above : depth j < depth (nb j d) := by rw [stepDepth,← rise]; omega
  have ax := toAxial (k.now _ above) (hb.axis 1 _)
  have a : alpha ≠ 0 := right_ne_zero_of_mul_eq_one reference_rotors.1
  have w : (c19Weight d:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by unfold c19Weight; split <;> norm_num)
  simp only [receiver,ax.1,ax.2.2.1,firstMatter k hb _ above,(hb.axis 2 (nb j d)).2.2.1,
    atNeighbor k d hd,mul_zero,true_and,and_true]
  exact mul_ne_zero (mul_ne_zero a (pow_ne_zero 2 (star_ne_zero.mpr a)))
    (mul_ne_zero w (litHead exampleLaunch pivot j))

theorem sampleNorm (y : ℝ) (q : Trace) (n : ℕ) :
    ‖amplitude y q n‖ = ‖readout y (q.u n) (q.v n) (q.u (n+1)) (q.v (n+1))‖ := by
  rw [amplitude,readout,normalizedSize,normalizedSize,demod,norm_mul,norm_pow,norm_star,
    circleNorm,one_pow,one_mul]
  rfl

theorem receiverOrder {y x : ℝ} (hy : High y) (hx : Low x)
    (j : CubicSite) {s : ℝ} (hb : Bath (Stage2.history s))
    (d : C19Neighbor) (hd : 0 < rise d) :
    let q := receiver j s d
    0 < ‖amplitude y q 1‖ ∧ 160*‖amplitude y q 1‖ < ‖amplitude x q 1‖ := by
  obtain ⟨p,r,u,t⟩ := firstSamples j hb d hd
  dsimp only
  rw [sampleNorm,sampleNorm,p,r,show 1+1 = (2:ℕ) by rfl,t]
  exact entryOrder hy hx u

theorem normalizedLaw {y : ℝ} (h : D t₀ y = 0) (q : Trace) :
    Law (-y) 1 (ratio y) q := by
  have k : star (circle (-y))*circle (-y)=1 := unit_circle _
  have step (n : ℕ) :
      demod (-y) 1 (ratio y) q (n+1) - demod (-y) 1 (ratio y) q n =
        drive 22 (-y) 1 (ratio y) q n := by
    obtain ⟨r,t⟩ := ratioRows h
    simp only [demod, Modes.signal, score, drive, Modes.residual, pow_succ]
    linear_combination (star (circle (-y)))^n *
      ((alpha*q.u (n+2)+(ratio y:ℂ)*beta*q.v (n+2))*k - q.u (n+1)*r - q.v (n+1)*t)
  intro N
  have v := Finset.sum_congr (s₁:=Finset.range N) rfl (fun n _ => step n)
  rw [Finset.sum_range_sub] at v
  simpa [demod,add_comm] using (sub_eq_iff_eq_add.mp v)

def transferSum (y : ℝ) (q : Trace) (N : ℕ) :=
  normalize y (∑ n ∈ Finset.range N, drive 22 (-y) 1 (ratio y) q (n+1))

theorem shiftLaw {y : ℝ} (h : D t₀ y = 0) (q : Trace) (N : ℕ) :
    amplitude y q (N+1) = amplitude y q 1 + transferSum y q N := by
  rw [amplitude,amplitude,normalizedLaw h q (N+1),normalizedLaw h q 1,
    Finset.sum_range_succ',Finset.sum_range_one]
  unfold transferSum normalize
  ring

theorem reversalCost {y x : ℝ} (hy : High y) (hx : Low x)
    (j : CubicSite) {s : ℝ} (hb : Bath (Stage2.history s))
    (d : C19Neighbor) (hd : 0 < rise d) (N : ℕ) :
    let q := receiver j s d
    ‖amplitude x q (N+1)‖ ≤ ‖amplitude y q (N+1)‖ →
      159*‖amplitude y q 1‖ < ‖transferSum y q N‖ + ‖transferSum x q N‖ := by
  intro q h
  have e : 160*‖amplitude y q 1‖ < ‖amplitude x q 1‖ := (receiverOrder hy hx j hb d hd).2
  have r := norm_sub_le (amplitude x q (N+1)) (transferSum x q N)
  rw [shiftLaw hx.2.2,add_sub_cancel_right] at r
  rw [shiftLaw hx.2.2,shiftLaw hy.2.2.2.2] at h
  linarith only [r,h,e,norm_add_le (amplitude y q 1) (transferSum y q N)]

end LightDeflection.MaxwellReuse
