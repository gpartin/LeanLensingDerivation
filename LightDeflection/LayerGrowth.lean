import LightDeflection.TransferChain
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (r : Run) (b t : ℤ)

def powerAt (k : ℕ) := light r (cut t k)
def momentRate (k : ℕ) := sensitivitySum (scan r (cut t k) (offset b))
def layerRate (k : ℕ) := sensitivitySum (crossAt r b t k)

theorem layerEq (h : Chain r b t) (k : ℕ) :
    layerRate r b t k = momentRate r b t (k+1) - momentRate r b t k := by
  let U := scan r (cut t k) (offset b)
  let V := scan r (cut t (k+1)) (offset b)
  have d (n) : DifferentiableAt ℝ (fun s => U s n) 0 := smoothScan _ _ _ _
  have f (n) : DifferentiableAt ℝ (fun s => V s n) 0 := smoothScan _ _ _ _
  have eq (s N) : crossAt r b t k s N = V s N - U s N := by
    unfold V U
    rw [momentStepAt]
    ring
  have term (n : ℕ) : deriv (fun s => sample (crossAt r b t k) s n) 0 =
      deriv (fun s => sample V s n) 0 - deriv (fun s => sample U s n) 0 := by
    have e : (fun s => sample (crossAt r b t k) s n) =
        (fun s => sample V s n) - (fun s => sample U s n) := by
      funext s
      simp only [Pi.sub_apply,sample,eq]
      ring
    rw [e]
    have du : DifferentiableAt ℝ (fun s => sample U s n) 0 := (d _).sub (d _)
    have dv : DifferentiableAt ℝ (fun s => sample V s n) 0 := (f _).sub (f _)
    exact (dv.hasDerivAt.sub du.hasDerivAt).deriv
  obtain ⟨_,p⟩ := (h.tails k).2
  obtain ⟨_,q⟩ := (h.tails (k+1)).2
  unfold layerRate momentRate sensitivitySum
  simp_rw [term]
  exact ((collect q (scanStart _ _ _) f).2.2).tsum_sub ((collect p (scanStart _ _ _) d).2.2)

/-- An upper bound on the loss permits amplification. The power must
nevertheless have a positive finite limit or grow beyond all bounds. -/
theorem fluxDichotomy (h : Chain r b t) :
    (∃ F : ℝ, 0 < F ∧ Tendsto (powerAt r t) atTop (𝓝 F)) ∨
      Tendsto (powerAt r t) atTop atTop := by
  let T (k : ℕ) := ∑ n ∈ Finset.range k, h.cap n
  let U (k : ℕ) := powerAt r t k + T k
  have mono : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n
    unfold U T powerAt
    rw [Finset.sum_range_succ]
    linarith only [le_of_tendsto (h.lossLaw n) (h.lossBound n)]
  have lim : Tendsto T atTop (𝓝 (∑' n, h.cap n)) := h.finite.hasSum.tendsto_sum_nat
  by_cases huge : BddAbove (Set.range U)
  · left
    have u := tendsto_atTop_ciSup mono huge
    have l : Tendsto (powerAt r t) atTop (𝓝 ((⨆ k, U k) - ∑' n, h.cap n)) := by
      simpa [U] using! (u.sub lim)
    exact ⟨_,(h.positive 0).1.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds l
      (Eventually.of_forall fun i => (h.positive i).2)),l⟩
  · right
    have big : Tendsto U atTop atTop := by
      apply tendsto_atTop.2
      intro z
      obtain ⟨_,⟨n,rfl⟩,hn⟩ := not_bddAbove_iff.mp huge z
      exact (eventually_ge_atTop n).mono fun _ hm => hn.le.trans (mono hm)
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [big.eventually (eventually_ge_atTop (x + ∑' n, h.cap n))] with n hn
    have cap : T n ≤ ∑' i, h.cap i := h.finite.sum_le_tsum _ (fun i _ => h.nonneg i)
    unfold U at hn
    linarith only [cap,hn]

def meanRate (n : ℕ) := (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, layerRate r b t k

theorem spatialSum (h : Chain r b t) (n : ℕ) :
    meanRate r b t n = (momentRate r b t n - momentRate r b t 0)/(n:ℝ) := by
  unfold meanRate
  simp_rw [layerEq r b t h]
  rw [Finset.sum_range_sub (momentRate r b t),div_eq_inv_mul]

theorem growth (h : Chain r b t) {J : ℝ} (m : Tendsto (meanRate r b t) atTop (𝓝 J)) :
    Tendsto (fun n : ℕ => momentRate r b t n / (n:ℝ)) atTop (𝓝 J) := by
  have a := m.add ((tendsto_const_nhds (x:=momentRate r b t 0)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [add_zero] at a
  apply a.congr'
  filter_upwards with n
  rw [spatialSum r b t h,← add_div,sub_add_cancel]

theorem centroidGrowth (h : Chain r b t) {J F : ℝ}
    (m : Tendsto (meanRate r b t) atTop (𝓝 J))
    (p : 0 < F) (transmit : Tendsto (powerAt r t) atTop (𝓝 F)) :
    Tendsto (fun n : ℕ => shift r b (cut t n) / (n:ℝ)) atTop (𝓝 (J / F)) := by
  apply ((growth r b t h m).div transmit p.ne').congr'
  filter_upwards with n
  simp only [Pi.div_apply,shift,powerAt,light,momentRate]
  ring

end LightDeflection.Dynamic.Flyby
