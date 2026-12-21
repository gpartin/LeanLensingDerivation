import LightDeflection.PairDirection
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- A local time filter on the laboratory chi component. -/
structure Window where
  p : ℂ
  q : ℂ
  r : ℂ
  s : ℂ

def Window.read (L : Window) (f : Field) : Field := fun n i =>
  L.p * f n i + L.q * f (n+1) i + L.r * f (n+2) i + L.s * f (n+3) i

def Window.gain (L : Window) (z : ℂ) := L.p + L.q*z + L.r*z^2 + L.s*z^3

def tone (z : ℂ) (u : CubicSite → ℂ) : Field := fun n i => z^n * u i

theorem readTone (L : Window) (z : ℂ) (u : CubicSite → ℂ) (n : ℕ) (i : CubicSite) :
    L.read (tone z u) n i = L.gain z * tone z u n i := by
  simp only [Window.read,Window.gain,tone,pow_add]
  ring

/-- Linear interpolation of the inverse gain of (T-c)(T-d) at a and b. -/
def scaleAt (a b c d : ℂ) := ((a-b)*(a-c)*(a-d))⁻¹
def selector (a b c d : ℂ) : Window :=
  let x := scaleAt a b c d
  let y := scaleAt b a c d
  let U := x+y
  let V := -(x*b+y*a)
  ⟨V*c*d,U*c*d - V*(c+d),V-U*(c+d),U⟩

theorem factored (a b c d z : ℂ) :
    (selector a b c d).gain z =
      scaleAt a b c d * ((z-b)*(z-c)*(z-d)) +
      scaleAt b a c d * ((z-a)*(z-c)*(z-d)) := by
  simp only [selector,Window.gain]
  ring

def calibrated (L : Window) (a b c d : ℂ) :=
  L.gain a = 1 ∧ L.gain b = 1 ∧ L.gain c = 0 ∧ L.gain d = 0

theorem calibration {a b c d : ℂ}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    calibrated (selector a b c d) a b c d := by
  have x := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ac)) (sub_ne_zero.mpr ad)
  have y := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab.symm) (sub_ne_zero.mpr bc)) (sub_ne_zero.mpr bd)
  simp [calibrated,factored]
  exact ⟨inv_mul_cancel₀ x,inv_mul_cancel₀ y⟩

theorem readSum (L : Window) (f g : Field) : L.read (f+g) = L.read f + L.read g := by
  funext n i
  simp only [Window.read,Pi.add_apply]
  ring

theorem isolate {L : Window} {a b c d : ℂ} (h : calibrated L a b c d)
    (u v w x : CubicSite → ℂ) :
    L.read (tone a u + tone b v + tone c w + tone d x) = tone a u + tone b v := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  funext n i
  simp only [readSum,Pi.add_apply,readTone,ha,hb,hc,hd,one_mul,zero_mul,add_zero]

theorem referenceSelector :
    ∃ a b c d, -Real.pi < a ∧ a < b ∧ b < 0 ∧ 0 < c ∧ c < d ∧ d < Real.pi/2 ∧
      seen 22 a ∧ seen 22 b ∧ seen 22 c ∧ seen 22 d ∧
      ∃ L : Window, calibrated L (alpha*circle a) (alpha*circle b)
        (alpha*circle c) (alpha*circle d) := by
  obtain ⟨a,b,c,d,l,ab,b0,c0,cd,r,p,q,u,v,_⟩ := complete (L:=22) (by norm_num) (by norm_num)
  refine ⟨a,b,c,d,l,ab,b0,c0,cd,r,p,q,u,v,_,calibration ?_ ?_ ?_ ?_ ?_⟩
  all_goals apply rotorNe <;> linarith [Real.pi_pos]

theorem readOdd (L : Window) (b : ℤ) (f : Field) :
    oddPart b (L.read f) = L.read (oddPart b f) := by
  funext n i
  simp only [Window.read,oddPart]
  ring
end LightDeflection.Dynamic.Flyby.Modes
