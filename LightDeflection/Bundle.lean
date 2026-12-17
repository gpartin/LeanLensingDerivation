import LightDeflection.Phase
import LightDeflection.Response

/-! A finite optical bundle and a sufficient test for a packet measurement.
No premise asserts that the packet is already deflected. -/
noncomputable section
namespace LightDeflection
open LeanMetric.Rays Filter Topology
variable {ι : Type} [Fintype ι]

def meanTurn (w b : ι → ℝ) (m L : ℝ) :=
  (∑ i, w i * heading eta m (b i) L L) / ∑ i, w i

theorem meanPositive {w b : ι → ℝ} {m L : ℝ} (hm : 0 < m) (hl : 0 < L)
    (hb : ∀ i, 0 < b i) (hw : ∀ i, 0 ≤ w i) (lit : ∃ i, 0 < w i) :
    0 < meanTurn w b m L := by
  have each (i : ι) : 0 < heading eta m (b i) L L := by
    rw [exitHeading]
    have h := hb i
    have hc := neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<2) outward) hm) h)
    exact mul_pos hc (by positivity)
  obtain ⟨j,hj⟩ := lit
  have h : 0 < ∑ i, w i := Finset.sum_pos' (fun i _ => hw i)
    ⟨j,Finset.mem_univ _,hj⟩
  exact div_pos (Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (each i).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (each j)⟩) h

/-- Leading local flux factors can change continuously. A transverse
integrated residual little-o in strength and an axial residual tending to
zero are sufficient. The native evolution must still establish these bounds. -/
theorem detectorLimit (b : ι → ℝ) (m L : ℝ)
    (W : ι → ℝ → ℝ) (S T : ℝ → ℝ)
    (hw : ∀ i, ContinuousAt (W i) 0)
    (total : 0 < ∑ i, W i 0)
    (transverseError : Tendsto (fun s => (T s - ∑ i, W i s * (s*heading eta m (b i) L L))/s)
      (𝓝[>] 0) (𝓝 0))
    (forwardError : Tendsto (fun s => S s - ∑ i, W i s * (1+s*(eta*m/dist (b i) L)))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => (T s / S s) / s) (𝓝[>] 0)
      (𝓝 (meanTurn (fun i => W i 0) b m L)) := by
  have ht : ContinuousAt (fun s => ∑ i, W i s * heading eta m (b i) L L) 0 :=
    by fun_prop
  have hs : ContinuousAt (fun s => ∑ i, W i s * (1+s*(eta*m/dist (b i) L))) 0 :=
    by fun_prop
  have tn := transverseError.add (ht.tendsto.mono_left nhdsWithin_le_nhds)
  have sn := forwardError.add (hs.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [zero_add,zero_mul,add_zero,mul_one] at tn sn
  apply (tn.div sn total.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with s h
  have hn : s ≠ 0 := ne_of_gt h
  have eq : (∑ i, W i s * (s*heading eta m (b i) L L)) =
      s * ∑ i, W i s * heading eta m (b i) L L := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Pi.div_apply,eq,sub_add_cancel]
  rw [sub_div,mul_div_cancel_left₀ _ hn,sub_add_cancel,div_right_comm]

/-- Any inward reading on this one-sided aperture requires at least a
first-order correction in the transverse flux. Sharp at T = 0. -/
theorem reversalCost {w b : ι → ℝ} {m L s T : ℝ} (hm : 0 < m) (hl : 0 < L)
    (hb : ∀ i, 0 < b i) (hw : ∀ i, 0 ≤ w i) (lit : ∃ i, 0 < w i)
    (hs : 0 < s) (inward : T ≤ 0) :
    0 < s * (∑ i, w i) * meanTurn w b m L ∧
    s * (∑ i, w i) * meanTurn w b m L ≤
      |T - ∑ i, w i * (s * heading eta m (b i) L L)| := by
  have ht := meanPositive hm hl hb hw lit
  obtain ⟨j,hj⟩ := lit
  have h : 0 < ∑ i, w i := Finset.sum_pos' (fun i _ => hw i)
    ⟨j,Finset.mem_univ _,hj⟩
  refine ⟨mul_pos (mul_pos hs h) ht,?_⟩
  have eq : s * (∑ i, w i) * meanTurn w b m L =
      ∑ i, w i * (s * heading eta m (b i) L L) := by
    rw [meanTurn,mul_assoc,mul_div_cancel₀ _ h.ne',Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact le_trans (by linarith only [inward]) (neg_le_abs _)

end LightDeflection
