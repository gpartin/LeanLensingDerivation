import LightDeflection.CoefficientLaw
import LightDeflection.FlightReturn

/-! From the physical slab sums to forward-only data. -/
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {r : Run} {b t : ℤ}

theorem finiteOutput (h : Chain r b t)
    (both : ∀ k, ∀ᶠ N in atTop, |lossAt r t k 0 N| ≤ h.cap k) :
    ∃ F : ℝ, 0 < F ∧ Tendsto (powerAt r t) atTop (𝓝 F) ∧
      F = light r t - ∑' k, (powerAt r t k - powerAt r t (k+1)) := by
  let d := fun n => powerAt r t n - powerAt r t (n+1)
  have abs (n) : ‖d n‖ ≤ h.cap n := by
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (h.lossLaw n).abs (both n)
  have sm : Summable d := h.finite.of_norm_bounded abs
  let f := light r t - ∑' k, d k
  have u : Tendsto (powerAt r t) atTop (𝓝 f) := by
    apply (sm.hasSum.tendsto_sum_nat.const_sub (light r t)).congr'
    filter_upwards with n
    change light r t - (∑ k ∈ Finset.range n, (powerAt r t k - powerAt r t (k+1))) = _
    have v := Finset.sum_range_sub (powerAt r t) n
    rw [show (∑ k ∈ Finset.range n, (powerAt r t k - powerAt r t (k+1))) =
      -(∑ k ∈ Finset.range n, (powerAt r t (k+1) - powerAt r t k)) by
        rw [← Finset.sum_neg_distrib]; simp only [neg_sub],v,
      show powerAt r t 0 = light r t by simp [powerAt,cut]]
    ring
  have p := le_of_tendsto_of_tendsto tendsto_const_nhds u
    (Eventually.of_forall fun k => (h.positive k).2)
  exact ⟨f,(h.positive 0).1.trans_le p,u,rfl⟩

variable (x : ∀ k, ReturnData r b (cut t k))

def forwardResult (B : ℝ) (P : Screens) (i : ℕ) :=
  B * deriv (fun s => Real.arctan (((x (P.n i)).forwardCenter s -
    (x (P.m i)).forwardCenter s) / separation (cut t (P.m i)) (cut t (P.n i)))) 0 / mu

def forwardRate (k : ℕ) := shift r b (cut t k) + (x k).bias

theorem rateLaw (h : Chain r b t) (k : ℕ) :
    forwardRate x k = (momentRate r b t k + deriv (x k).first 0) /
      (powerAt r t k + (x k).power 0) := by
  have a := (h.passage k).positive.ne'
  have p : collected (scan r (cut t k) mass) 0 + (x k).power 0 ≠ 0 := (x k).positive.ne'
  unfold forwardRate ReturnData.bias shift momentRate powerAt light
  field_simp
  ring

theorem forwardCoefficient (h : Chain r b t) (sym : reflected b r.A = r.A)
    {J F K R : ℝ} (energy : Tendsto (powerAt r t) atTop (𝓝 F))
    (side : Tendsto (meanRate r b t) atTop (𝓝 J))
    (backEnergy : Tendsto (fun k => (x k).power 0) atTop (𝓝 R))
    (backMoment : Tendsto (fun k : ℕ => deriv (x k).first 0 / (k:ℝ)) atTop (𝓝 K))
    (pos : 0 < F+R) (B : ℝ) (P : Screens) :
    Tendsto (forwardResult x B P) atTop (𝓝 (B*(J+K)/(mu*(F+R)))) := by
  have g : Tendsto (fun n : ℕ => forwardRate x n / (n:ℝ)) atTop (𝓝 ((J+K)/(F+R))) := by
    apply (((growth r b t h side).add backMoment).div (energy.add backEnergy) pos.ne').congr'
    filter_upwards with n
    simp only [Pi.div_apply,rateLaw x h]
    ring
  have d := ((secant (forwardRate x) g P).const_mul B).div_const mu
  rw [show B*((J+K)/(F+R))/mu = B*(J+K)/(mu*(F+R)) by
    have m := mu_pos
    field_simp] at d
  apply d.congr'
  filter_upwards with i
  have eq : separation (cut t (P.m i)) (cut t (P.n i)) = (P.n i:ℝ)-P.m i := by
    simp [separation,cut]
  rw [forwardResult,ReturnData.differenceLaw _ _ sym (h.passage _) (h.passage _),
    (twoPlanes r sym (h.passage _) (h.passage _)).2.deriv,eq,forwardRate,forwardRate]
  ring

end LightDeflection.Dynamic.Flyby
