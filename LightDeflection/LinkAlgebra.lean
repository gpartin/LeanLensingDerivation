import LightDeflection.Coherence
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def yc (p u : ℂ) := 1+star p*u/361
def yp (r u : ℂ) := -(star r*u)/361

theorem complexWork (p r u v : ℂ) :
    dotR (yc p u) (yc p u+yc p v) + dotR (yp r u) (yp r u+yp r v) =
    pairWork p r u v := by
  simp [pairWork,dotR,yc,yp,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,div_eq_mul_inv]
  ring

theorem scaleDot (A x y : ℂ) :
    dotR (A*x) (gain*(A*y)) = (2/361)*Complex.normSq A*dotR x y := by
  have eq : gain = ((2/361 : ℝ):ℂ) := by
    change 2*((((1/19:ℝ):ℂ))^2) = _
    push_cast
    ring
  rw [eq]
  simp [dotR,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

def factor (w : ℝ) (A : ℂ) := w^2 * Complex.normSq A / 361
theorem linkWork (w : ℝ) (A p r u v : ℂ) :
    w*(dotR (A*yc p u) (gain*((w:ℂ)*(A*yc p u)+(w:ℂ)*A*yc p v)) +
       dotR (A*yp r u) (gain*((w:ℂ)*(A*yp r u)+(w:ℂ)*A*yp r v)))/2 =
      factor w A * pairWork p r u v := by
  have h (x y : ℂ) : dotR (A*x) (gain*((w:ℂ)*(A*x)+(w:ℂ)*A*y)) =
      (2/361)*Complex.normSq A*(w*dotR x (x+y)) := by
    rw [show (w:ℂ)*(A*x)+(w:ℂ)*A*y = A*((w:ℂ)*(x+y)) by ring,scaleDot]
    simp [dotR,Complex.mul_re,Complex.mul_im]
    ring_nf
    simp
  rw [h,h,← complexWork,factor]
  ring

theorem forceAtRest {q : History} (h : Stage1.FreelyEvolves Wave.tick q)
    (n : ℕ) (i : CubicSite) (old : axial (q n) i) (now : axial (q (n + 1)) i) :
    dc q n i 0 = gain * ∑ d : C19Neighbor, (c19Weight d:ℂ)*pullC (q (n+1)) i (nb i d) 0 ∧
    dp q n i 0 = gain * ∑ d : C19Neighbor, (c19Weight d:ℂ)*pullP (q (n+1)) i (nb i d) 0 := by
  have hc : pullC (q (n+1)) i i 0 = 0 := by simp [pullC,axialArea now,adj_formula,now.1]
  have hp : pullP (q (n+1)) i i 0 = 0 := by simp [pullP,axialArea now,adj_formula]
  obtain ⟨c,p⟩ := decompose (q (n+1)) i 0
  rw [dc,dp,forced h n]
  simp only [advance_formula,advanceRow_formula,c,p,onC,onP,bonds,hc,hp,now.1,now.2.2.1,old.1,
    old.2.2.1,
    gain,sub_zero,mul_zero,zero_add]
  constructor <;> ring

end LightDeflection.Dynamic
