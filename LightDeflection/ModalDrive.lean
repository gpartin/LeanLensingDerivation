import LightDeflection.OccupiedPhases
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev A (L : ℝ) := diagonalA dt radius0 pop0 L
abbrev B (L : ℝ) := diagonalB dt radius0 pop0 L
abbrev C (L : ℝ) := coupling dt radius0 pop0 L

structure Trace where
  u : ℕ → ℂ
  v : ℕ → ℂ

def residual (L : ℝ) (q : Trace) (n : ℕ) : ℂ × ℂ :=
  (alpha*q.u (n+2) - (A L*q.u (n+1) + C L*q.v (n+1) - star alpha*q.u n),
   beta*q.v (n+2) - (B L*q.v (n+1) + C L*q.u (n+1) - star beta*q.v n))

def signal (x : ℝ) (U V : ℂ) (q : Trace) (n : ℕ) :=
  score alpha beta (circle x) U V (q.u n) (q.v n) (q.u (n+1)) (q.v (n+1))

def demod (x : ℝ) (U V : ℂ) (q : Trace) (n : ℕ) :=
  star (circle x)^n * signal x U V q n

def drive (L x : ℝ) (U V : ℂ) (q : Trace) (n : ℕ) :=
  star (circle x)^n * (U*(residual L q n).1 + V*(residual L q n).2)

/-- This identity is exact on any measured history, even when the homogeneous
linearized equation fails. It is a forced recurrence for a fixed row. -/
theorem forcedScore {L x : ℝ} (h : seen L x) :
    ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧
      (∀ q : Trace, ∀ N, demod x U V q N =
        signal x U V q 0 + ∑ n ∈ Finset.range N, drive L x U V q n) ∧
      ∀ q u : ℂ, alpha.re ≤ q.re → u ≠ 0 →
        score alpha beta (circle x) U V (alpha*(q*u)) 0 u 0 ≠ 0 := by
  obtain ⟨_,U,V,hu,hv,prop,light,_⟩ := h
  refine ⟨U,V,hu,hv,?_,light⟩
  intro q N
  obtain ⟨a,b,_⟩ := reference_rotors
  have z := unit_circle x
  have step (n : ℕ) : demod x U V q (n+1) - demod x U V q n = drive L x U V q n := by
    let f := (residual L q n).1
    let g := (residual L q n).2
    have r : alpha * (q.u (n+2)-star alpha*f) =
        A L*q.u (n+1)+C L*q.v (n+1)-star alpha*q.u n := by
      unfold unit at a
      have e : f = alpha*q.u (n+2)-(A L*q.u (n+1)+C L*q.v (n+1)-star alpha*q.u n) := rfl
      linear_combination -f*a - e
    have s : beta * (q.v (n+2)-star beta*g) =
        B L*q.v (n+1)+C L*q.u (n+1)-star beta*q.v n := by
      unfold unit at b
      have e : g = beta*q.v (n+2)-(B L*q.v (n+1)+C L*q.u (n+1)-star beta*q.v n) := rfl
      linear_combination -g*b - e
    have e := prop _ _ _ _ _ _ r s
    have j : signal x U V q (n+1) = circle x*(signal x U V q n + U*f + V*g) := by
      unfold signal score
      unfold score at e
      unfold unit at a b
      linear_combination e + U*circle x*f*a + V*circle x*g*b
    unfold demod
    rw [j,pow_succ]
    change _ = star (circle x)^n * (U*f+V*g)
    unfold unit at z
    linear_combination star (circle x)^n * (signal x U V q n + U*f + V*g)*z
  have u := Finset.sum_congr (s₁:=Finset.range N) rfl (fun n _ => step n)
  rw [Finset.sum_range_sub] at u
  simpa [demod,add_comm] using (sub_eq_iff_eq_add.mp u)

/-- Convergence needs convergence of the signed complex driving series.
A bound on the norm of its sum below the initial score is a sufficient survival test. -/
theorem persists {x L : ℝ} {U V : ℂ} {q : Trace}
    (law : ∀ N, demod x U V q N =
        signal x U V q 0 + ∑ n ∈ Finset.range N, drive L x U V q n)
    (hs : Summable (drive L x U V q)) :
    Tendsto (demod x U V q) atTop (𝓝 (signal x U V q 0 + ∑' n, drive L x U V q n)) ∧
    (‖∑' n, drive L x U V q n‖ < ‖signal x U V q 0‖ →
      signal x U V q 0 + ∑' n, drive L x U V q n ≠ 0) := by
  constructor
  · exact (tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat).congr fun n => (law n).symm
  · intro bound h
    have e := eq_neg_of_add_eq_zero_left h
    rw [e,norm_neg] at bound
    exact (lt_irrefl _ bound)

end LightDeflection.Dynamic.Flyby.Modes
