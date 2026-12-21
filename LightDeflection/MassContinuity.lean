import LightDeflection.MassControls
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Infinite-lattice local version of LeanGauge.Matter.continuity.
Only the 18 neighbors enter, so no summability of the infinite bath is used. -/
def torque (u v : C3) := ∑ k, (star (u k)*v k).im

theorem torqueAdj (p c z : C3) : torque p (adj c z) = torque (wedge c p) z := by
  simp [torque,adj,wedge,Fin.sum_univ_succ,Complex.mul_im,Complex.mul_re]
  ring

theorem rowTorque (p c z : C3) :
    torque p (kickP p c z) = -2/361 * torque (wedge c p) z := by
  rw [← torqueAdj]
  unfold torque
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [kickP,c3Add,c3ScaleReal,Complex.mul_im,Complex.mul_re]
  ring

theorem lapTorque (q : Q) (i : CubicSite) :
    torque (W q i) (lap (W q) i) = ∑ d, 361*c19Weight d*flow q i (nb i d) := by
  unfold torque lap scalarC19Laplacian
  simp only [Finset.mul_sum,Complex.im_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [flowArea,← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [nb,Complex.mul_im,Complex.mul_re]
  ring

theorem timeTorque (x q : Q) (i : CubicSite) :
    charge q (advance (1/19) x q) i - charge x q i =
      (1/19)*torque (q.psi i) (kickP (q.psi i) (q.chi i) (lap (W q) i)) := by
  unfold charge LeanGauge.Matter.charge torque
  rw [← sub_div,← Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [LeanGauge.Matter.cross,asState,advance,advanceRow,Complex.mul_im,Complex.mul_re,pow_two]
  ring

theorem continuity (x q : Q) (i : CubicSite) :
    charge q (advance (1/19) x q) i - charge x q i =
      (1/19)*∑ d, -2*c19Weight d*flow q i (nb i d) := by
  rw [timeTorque,rowTorque,show wedge (q.chi i) (q.psi i) = W q i from rfl,
      lapTorque]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem flowRev (q : Q) (i j : CubicSite) : flow q j i = -flow q i j := by
  rw [flowArea,flowArea,← mul_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp [Complex.mul_im]
  ring

def inside (A : Patch) (q : ℕ → Q) (n : ℕ) :=
  ∑ i ∈ A, charge (q n) (q (n+1)) i

set_option maxHeartbeats 1500000 in
theorem transfer (A : Patch) (x q : Q) :
    (∑ i ∈ A, charge q (advance (1/19) x q) i) - (∑ i ∈ A, charge x q i) =
      (1/19)*across A (flow q) := by
  let T : LightDeflection.Dynamic.Flyby.Bond := fun i d => -2*c19Weight d*flow q i (nb i d)
  have rev : ∀ i d, T (nb i d) (c19Reverse d) = -T i d := by
    intro i d
    unfold T
    rw [weightBack,reverseSite,flowRev q i]
    ring
  have h := bondInterior rev (w:=fun _ _ => 1) (by intros i d; rfl) A
  simp only [LightDeflection.Dynamic.interior,Finset.sum_filter,Finset.sum_product,one_mul] at h
  rw [← Finset.sum_sub_distrib]
  simp only [continuity,← Finset.mul_sum]
  apply congrArg (fun r : ℝ => 1/19*r)
  rw [← zero_add (across A _),← h,across,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases v : nb i d ∈ A <;> simp [v,T]

theorem releaseLaw (A : Patch) (v : Shape) (d : Prior) (s t : ℝ) :
    let q := probe v d t s
    inside A q 1 = inside A q 0 ∧
      inside A q 2 - 2*inside A q 1 + inside A q 0 = (1/19)*across A (flow (q 2)) := by
  intro q
  have a : inside A q 1 - inside A q 0 = 1/19 * across A (flow (now v t s)) :=
    transfer A (before v d t s) (now v t s)
  have b : inside A q 2 - inside A q 1 = 1/19 * across A (flow (q 2)) :=
    transfer A (q 1) (q 2)
  simp [across,still] at a
  constructor <;> linarith
end LightDeflection.Matter
