import LightDeflection.MirrorNorm
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def regularRows (L : ℝ → Rows) := ∀ c i, DifferentiableAt ℝ (fun s => L s c i) 0
def tangent (L : ℝ → Rows) : Rows := fun c i => deriv (fun s => L s c i) 0

theorem loadSmooth {x : ℝ → Q} (h : regular x) (D : Patch) (β : ℝ) :
    regularRows (fun s => loads D (x s) β) := by
  have p (i k : CubicSite) (c : Fin 3) : DifferentiableAt ℝ
      (fun s => rows (x s) β c i k) 0 := by
    have w := areaSmooth h k
    have u := adjSmooth (x:=fun s => (x s).psi i) (y:=fun s => W (x s) k) (h.2 i) w 0
    have v := adjSmooth (x:=fun s => (x s).chi i) (y:=fun s => W (x s) k) (h.1 i) w 0
    have t := h.1 k 0
    fin_cases c <;> simp [rows,pullP] <;> fun_prop
  intro c r
  unfold loads gather
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro d _
  have place (i k : CubicSite) :
      DifferentiableAt ℝ (fun s => if r = i then rows (x s) β c i k else 0) 0 := by
    by_cases e : r = i
    · simp only [ite_eq_left e]; exact p i k c
    · simp only [ite_eq_right e]; exact differentiableAt_const _
  exact ((place i (nb i d)).sub (place (nb i d) i)).const_mul _

private theorem turnSmooth {x y f : ℝ → ℂ}
    (a : DifferentiableAt ℝ x 0) (b : DifferentiableAt ℝ y 0)
    (t : DifferentiableAt ℝ (fun s => 2*y s - x s + f s) 0) :
    DifferentiableAt ℝ f 0 := by
  have v := t.sub ((b.const_mul 2).sub a)
  have eq : (fun s => 2*y s - x s + f s) - ((fun s => 2*y s) - x) = f := by
    funext s
    exact add_sub_cancel_left _ _
  rw [eq] at v
  exact v

attribute [local irreducible] Screen.push


theorem motionSmooth {a x : ℝ → Q} (ha : regular a) (hx : regular x) (α β μ : ℝ) :
    regularRows (fun s => motionRows (a s) (x s) α β μ) := by
  intro c i
  have t := nextSmooth ha hx
  have chi := turnSmooth (x:=fun s => (a s).chi i 0) (y:=fun s => (x s).chi i 0)
    (f:=fun s => (Wave.tick:ℂ)^2 * Screen.push .chi (x s) i 0)
    (ha.1 i 0) (hx.1 i 0) (by unfold Screen.push; exact t.1 i 0)
  have psi := turnSmooth (x:=fun s => (a s).psi i 0) (y:=fun s => (x s).psi i 0)
    (f:=fun s => (Wave.tick:ℂ)^2 * Screen.push .psi (x s) i 0)
    (ha.2 i 0) (hx.2 i 0) (by unfold Screen.push; exact t.2 i 0)
  have u := (hx.1 i 0).sub (ha.1 i 0)
  have v := (hx.2 i 0).sub (ha.2 i 0)
  have z := (chi.add (u.const_mul (2*(α:ℂ)))).add ((hx.1 i 0).const_mul (μ:ℂ))
  fin_cases c
  · exact z
  · exact ((u.const_mul 2).add chi).sub (z.const_mul (β:ℂ))
  · exact (v.const_mul 2).add psi

variable {L R : ℝ → Rows} (E : Patch)

theorem sumSize (a : regularRows L) (b : regularRows R) :
    Tendsto (fun s => size E (L s + R s)) (𝓝[>] 0) (𝓝 (size E (L 0 + R 0))) := by
  have t (c i) := ((((a c i).add (b c i)).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).norm.pow 2
  simp only [size,squared,Complex.normSq_eq_norm_sq,Pi.add_apply]
  exact (tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun i _ => t c i).sqrt

theorem deltaSize (a : regularRows L) (b : regularRows R) (z : L 0 = R 0) :
    Tendsto (fun s => size E (L s - R s) / s) (𝓝[>] 0)
      (𝓝 (size E (tangent L - tangent R))) := by
  have t (c i) : Tendsto (fun s => Complex.normSq (L s c i - R s c i) / s^2) (𝓝[>] 0)
      (𝓝 (Complex.normSq (tangent L c i - tangent R c i))) := by
    have k := (slopeRight ((a c i).hasDerivAt.sub (b c i).hasDerivAt)).norm.pow 2
    simpa only [Pi.sub_apply,z,sub_self,sub_zero,tangent,norm_smul,Real.norm_eq_abs,Complex.normSq_eq_norm_sq,
      mul_pow,sq_abs,inv_pow,div_eq_inv_mul] using k
  have all := (tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun c _ =>
    tendsto_finsetSum E fun i _ => t c i).sqrt
  apply all.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have u : 0 < s := hs
  have e := Real.sqrt_div (positive E (L s - R s)) (s^2)
  rw [Real.sqrt_sq u.le] at e
  rw [size,← e]
  simp only [squared,Finset.sum_div,Pi.sub_apply]

def coefficient (E : Patch) (L V R W : ℝ → Rows) :=
  (size E (tangent L - tangent R) * size E (V 0 + W 0) +
   size E (L 0 + R 0) * size E (tangent V - tangent W))/4

theorem normalized {V W : ℝ → Rows} (a : regularRows L) (b : regularRows V)
    (c : regularRows R) (d : regularRows W) (p : L 0 = R 0) (q : V 0 = W 0) :
    Tendsto (fun s => envelope E (L s) (V s) (R s) (W s)/s) (𝓝[>] 0)
      (𝓝 (coefficient E L V R W)) := by
  have k := (((deltaSize E a c p).mul (sumSize E b d)).add
    ((sumSize E a c).mul (deltaSize E b d q))).div_const 4
  apply k.congr
  intro s
  unfold envelope
  ring

end LightDeflection.Dynamic.Links.Collective
