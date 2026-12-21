import LightDeflection.MassCompare
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2 V37WeakSourceBalance
open scoped LeanEinstein.Stage2

/-- A closed surface whose cut bonds avoid the source site. -/
def surrounds (A : Patch) := (0:CubicSite) ∈ A ∧ ∀ d, nb 0 d ∈ A

def across (A : Patch) (J : CubicSite → CubicSite → ℝ) :=
  ∑ i ∈ A, ∑ d, if nb i d ∈ A then 0 else -2 * c19Weight d * J i (nb i d)

def measures (f : CubicSite → ℝ → ℂ) (m : ℝ) :=
  ∀ i j : CubicSite, i ≠ 0 → j ≠ 0 →
    HasDerivAt (reading f i j) (m*(dclock j-dclock i)) 0

theorem closedSum {A : Patch} (ha : surrounds A) (m : ℝ) :
    across A (fun i j => m*(dclock j-dclock i)) = 12*m/χref := by
  let T : LightDeflection.Dynamic.Flyby.Bond := fun i d => -2 * c19Weight d * (m*(dclock (nb i d)-dclock i))
  have rev : ∀ i d, T (nb i d) (c19Reverse d) = -T i d := by
    intro i d
    unfold T
    rw [weightBack,reverseSite]
    ring
  have h := bondInterior rev (w:=fun _ _ => 1) (by intros i d; rfl) A
  simp only [LightDeflection.Dynamic.interior,Finset.sum_filter,Finset.sum_product,one_mul] at h
  have all (i) : (∑ d, T i d) = 12*m/χref * (if i = 0 then 1 else 0) := by
    rw [← c19_slice_kernel_fundamental i,radialLaplacian,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    unfold T normalizedWeight dclock nb
    ring
  have total : (∑ i ∈ A, ∑ d, T i d) = 12*m/χref := by
    simp [all,ha.1]
  rw [← total,← zero_add (across A _),← h,across,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases v : nb i d ∈ A <;> simp [v,T]

theorem surfaceLaw {A : Patch} (ha : surrounds A) {f : CubicSite → ℝ → ℂ} {m : ℝ}
    (a : measures f m) :
    HasDerivAt (fun s => across A (fun i j => reading f i j s)) (12*m/χref) 0 := by
  rw [← closedSum ha m]
  unfold across
  apply HasDerivAt.fun_sum
  intro i hi
  apply HasDerivAt.fun_sum
  intro d _
  by_cases h : nb i d ∈ A
  · simp only [h,ite_true]; exact hasDerivAt_const _ _
  · have ni : i ≠ 0 := fun e => h (e.symm ▸ ha.2 d)
    have nj : nb i d ≠ 0 := fun e => h (e.symm ▸ ha.1)
    simp only [h,ite_false]
    exact (a i _ ni nj).const_mul _

theorem againstSource {A : Patch} (ha : surrounds A) {f : CubicSite → ℝ → ℂ} {m : ℝ}
    (a : measures f m) (n : ℕ) :
    D * deriv (fun s => across A (fun i j => reading f i j s)) 0 =
      m * deriv (fun s => nativeEnergy (history s n) (history s (n+1)) 0) 0 := by
  rw [(surfaceLaw ha a).deriv,((measured_point_response n).1 0).deriv,ite_eq_left rfl]
  ring

theorem surfaceSplit {A : Patch} (ha : surrounds A) :
    0 < deriv (fun s => across A (fun i j => reading tuned i j s)) 0 ∧
    deriv (fun s => across A (fun i j => reading tuned i j s)) 0 <
    deriv (fun s => across A (fun i j => reading uniform i j s)) 0 := by
  have x : measures tuned localScale := fun i j h k => (twoReadings i j h k).1
  have y : measures uniform fixedScale := fun i j h k => (twoReadings i j h k).2
  rw [(surfaceLaw ha x).deriv,(surfaceLaw ha y).deriv]
  obtain ⟨a,b⟩ := distinctScale
  exact ⟨by positivity,div_lt_div_of_pos_right (by linarith) (by norm_num)⟩
end LightDeflection.Matter
