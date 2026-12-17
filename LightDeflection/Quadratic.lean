import LightDeflection.WorkDifference
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- A finite coefficient in the right-hand quadratic scaling limit. -/
def QuadraticAt (f : ℝ → ℝ) := ∃ L : ℝ, Tendsto (fun s => f s / s^2) (𝓝[>] 0) (𝓝 L)

theorem QuadraticAt.plus {f g : ℝ → ℝ} (h : QuadraticAt f) (k : QuadraticAt g) :
    QuadraticAt (fun s => f s + g s) := by
  obtain ⟨a,u⟩ := h
  obtain ⟨b,v⟩ := k
  exact ⟨a+b,by simpa only [add_div] using u.add v⟩

theorem QuadraticAt.scale {f : ℝ → ℝ} (h : QuadraticAt f) (c : ℝ) :
    QuadraticAt (fun s => c * f s) := by
  obtain ⟨a,u⟩ := h
  exact ⟨c*a,by simpa only [mul_div_assoc] using u.const_mul c⟩

theorem quadraticSum {α : Type} (D : Finset α) (f : α → ℝ → ℝ)
    (h : ∀ i, QuadraticAt (f i)) :
    QuadraticAt (fun s => ∑ i ∈ D, f i s) := by
  unfold QuadraticAt at h
  choose L t using h
  refine ⟨∑ i ∈ D, L i,?_⟩
  simp only [Finset.sum_div]
  exact tendsto_finsetSum D fun i _ => t i

theorem slopeRight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : E} (h : HasDerivAt f a 0) :
    Tendsto (fun s : ℝ => s⁻¹ • (f s - f 0)) (𝓝[>] 0) (𝓝 a) := by
  have m : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  simpa only [zero_add] using (hasDerivAt_iff_tendsto_slope_zero.mp h).mono_left m

theorem normChange {f : ℝ → ℂ} (h : DifferentiableAt ℝ f 0) :
    QuadraticAt (fun s => Complex.normSq (f s - f 0)) := by
  refine ⟨‖deriv f 0‖^2,?_⟩
  have p := (slopeRight h.hasDerivAt).norm.pow 2
  simpa only [norm_smul,Real.norm_eq_abs,Complex.normSq_eq_norm_sq,mul_pow,sq_abs,
    inv_pow,div_eq_inv_mul] using p

theorem bothQuadratic {f g : ℝ → ℂ} (h : DifferentiableAt ℝ f 0)
    (k : DifferentiableAt ℝ g 0) :
    QuadraticAt (fun s => bothCost (f s) (g s) (f 0) (g 0)) := by
  simpa only [bothCost,pairCost,div_eq_inv_mul] using
    ((normChange h).plus (normChange k)).scale 2⁻¹

end LightDeflection.Dynamic
