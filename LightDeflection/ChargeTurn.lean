import LightDeflection.CoreSplit
noncomputable section
namespace LightDeflection.ChargeTurn
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.MetricTransfer LightDeflection.MixedOnset
open scoped LeanEinstein.Stage2
open LightDeflection.CoreOnset
set_option maxHeartbeats 500000


variable {A : Patch} {w : History} {s : ℝ}

/-- Drift across all affected links, using the complete causal region.
n indexes the current layer, not a new launch. -/
def current (A : Patch) (w : History) (n : ℕ) (s : ℝ) :=
  Matter.drift (reach A n) inwardChart (MixedOnset.packet A w s n)

def change (A : Patch) (w : History) (n : ℕ) (s : ℝ) :=
  current A w n s - current A w n 0

def shift (A : Patch) (w : History) (s : ℝ) (n : ℕ) :=
  MixedOnset.position A w s n - MixedOnset.position A w 0 n

theorem step (p : polar (w 0)) (h : Bath (history s)) (n : ℕ) :
    shift A w s (n+1) - shift A w s n =
      ((1/19) / initial A w) * change A w (n+1) s := by
  have pair (t : ℝ) (b : Bath (history t)) :
      MixedOnset.position A w t (n+1) - MixedOnset.position A w t n =
        (1/19) * current A w (n+1) t / initial A w := by
    have e := bodyVelocity (valid A w b) (n:=n) (Finset.Subset.refl _) inwardChart
    rw [amountEq p] at e
    exact e
  unfold shift change
  rw [sub_sub_sub_comm,pair s h,pair 0 environment.self_of_nhds.1]
  ring

/-- Over any later measurement window, signed contributions must
be accumulated along the same history. No shared peak is assumed. -/
theorem window (p : polar (w 0)) (h : Bath (history s)) (m N : ℕ) :
    shift A w s (m+N) - shift A w s m =
      ((1/19) / initial A w) * ∑ k ∈ Finset.range N, change A w (m+k+1) s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,mul_add,← ih,← step p h]
    rw [← Nat.add_assoc]
    abel

theorem second :
    HasDerivAt (change A w 2) (MixedOnset.coefficient A w) 0 := by
  apply ((slopeEq A w).sub_const (current A w 2 0)).congr_of_eventuallyEq
  filter_upwards [environment] with t h
  exact congrArg (fun x => x - current A w 2 0) (shell h.1 A w)

def rateAt (A : Patch) (w : History) (n : ℕ) (i : CubicSite) (k : Fin 3) :=
  deriv (fun s => W (MixedOnset.packet A w s n) i k) 0

def slope (A : Patch) (w : History) (n : ℕ) :=
  let f := W (MixedOnset.packet A w 0 n)
  let r := rateAt A w n
  ∑ i ∈ reach A n, ∑ d : C19Neighbor,
    (inwardChart (nb i d)-inwardChart i)*c19Weight d *
      (-(1/361)*∑ k, (star (r i k)*f (nb i d) k + star (f i k)*r (nb i d) k).im)

theorem derivative (n : ℕ) : HasDerivAt (change A w n) (slope A w n) 0 := by
  suffices h : HasDerivAt (current A w n) (slope A w n) 0 from h.sub_const _
  have h := areaSmooth (x:=fun s => MixedOnset.packet A w s n) (launchRegular A w n)
  unfold current
  simp only [Matter.drift,flowArea,slope,rateAt]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro d _
  apply HasDerivAt.const_mul
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k _
  exact PairReflection.localVariation (h i k) (h (nb i d) k)

/-- Axial matter row needed in addition to CoreSplit.fields. -/
theorem axial (x y : Q) (b : CoreSplit.plane y) (i : CubicSite) :
    (advance (1/19) x y).psi i 2 = 2*y.psi i 2 - x.psi i 2 +
      (-((density (y.psi i) + density (y.chi i) : ℝ):ℂ)*y.psi i 2 -
        2*star (y.chi i 0)*lap (W y) i 1/361)/361 := by
  simp [advance,advanceRow,kickP,adj,c3Add,c3ScaleReal,(b i).2]
  ring

attribute [local irreducible] current MixedOnset.initial MixedOnset.position MixedOnset.coefficient slope

theorem decreases {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0)
    (z : f 0 = 0) (n : d < 0) : ∀ᶠ s : ℝ in 𝓝[>] 0, f s < 0 :=
  CoreOnset.falls h.differentiableAt z (h.deriv.symm ▸ n)

theorem zero (A : Patch) (w : History) (n : ℕ) : change A w n 0 = 0 :=
  sub_self _

/-- The broad certificate needs no sign for the third current itself. -/
theorem rebound (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < initial A w)
    (net : slope A w 3 + MixedOnset.coefficient A w < 0)
    (gain : MixedOnset.coefficient A w - slope A w 3 < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, shift A w s 3 < 0 ∧
      shift A w s 2 < shift A w s 3 - shift A w s 2 := by
  have a := (derivative (A:=A) (w:=w) 3).add (second (A:=A) (w:=w))
  have d := (second (A:=A) (w:=w)).fun_sub (derivative (A:=A) (w:=w) 3)
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds,
    decreases a (by simp only [Pi.add_apply,zero,add_zero]) net,
    decreases d (by simp only [zero,sub_zero]) gain] with s hs x y
  have one : shift A w s 1 = 0 := sub_eq_zero.mpr (positionOne p q A hs.1)
  have two := step (A:=A) p hs.1 1
  rw [one,sub_zero] at two
  have three := step (A:=A) p hs.1 2
  have c : 0 < (1/19) / initial A w := by positivity
  constructor
  · change change A w 3 s + change A w 2 s < 0 at x
    have t := mul_neg_of_pos_of_neg c x
    rw [mul_add,← three,← two] at t
    rwa [sub_add_cancel] at t
  · rw [three,two]
    exact mul_lt_mul_of_pos_left (sub_neg.mp y) c

/-- The return is strictly positive but smaller than one sixteenth
of the previous deficit. The inequalities compare shifts, not sites. -/
theorem partialReturn (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < initial A w)
    (out : MixedOnset.coefficient A w < 0)
    (lo : -(200 * slope A w 3 + MixedOnset.coefficient A w) < 0)
    (hi : 16 * slope A w 3 + MixedOnset.coefficient A w < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, shift A w s 2 < shift A w s 3 ∧ shift A w s 3 < 0 ∧
      1 / 200 < (shift A w s 3 - shift A w s 2) / (-shift A w s 2) ∧
      (shift A w s 3 - shift A w s 2) / (-shift A w s 2) < 1 / 16 := by
  have d := derivative (A:=A) (w:=w) 3
  have l := ((d.const_mul 200).add (second (A:=A) (w:=w))).neg
  have u := (d.const_mul 16).add (second (A:=A) (w:=w))
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds,
    positionTwo p q pos out,
    decreases l (by simp only [Pi.neg_apply,Pi.add_apply,zero,mul_zero,add_zero,neg_zero]) lo,
    decreases u (by simp only [Pi.add_apply,zero,mul_zero,add_zero]) hi] with s hs a b c
  have one : shift A w s 1 = 0 := sub_eq_zero.mpr (positionOne p q A hs.1)
  have two := step (A:=A) p hs.1 1
  rw [one,sub_zero] at two
  have three := step (A:=A) p hs.1 2
  have g : 0 < (1/19) / initial A w := by positivity
  have x : shift A w s 2 < 0 := sub_neg.mpr a
  change -(200 * change A w 3 s + change A w 2 s) < 0 at b
  change 16 * change A w 3 s + change A w 2 s < 0 at c
  have scale (k : ℝ) : (1/19) / initial A w * (k * change A w 3 s + change A w 2 s) =
      k * (shift A w s 3 - shift A w s 2) + shift A w s 2 := by
    rw [mul_add,mul_left_comm,← three,← two]
  have lb := mul_pos g (neg_neg_iff_pos.mp b)
  have ub := mul_neg_of_pos_of_neg g c
  rw [scale] at lb ub
  rw [lt_div_iff₀ (neg_pos.mpr x),div_lt_iff₀ (neg_pos.mpr x)]
  constructor
  · linarith only [lb,x]
  refine ⟨?_,?_,?_⟩ <;> linarith only [lb,ub,x]

end LightDeflection.ChargeTurn
