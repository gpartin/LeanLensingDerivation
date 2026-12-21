import LightDeflection.BodyCharge
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

variable {q r : ℕ → Q} {A D : Patch}

/-- Both orientations are counted, cancelling the factor two in continuity. -/
def drift (D : Patch) (u : Shape) (y : Q) :=
  ∑ i ∈ D, ∑ d, (u (nb i d)-u i)*c19Weight d*flow y i (nb i d)

theorem momentStep (b : Dressed q r A) {n : ℕ} (cover : reach A n ⊆ D) (u : Shape) :
    moment D u q r (n+1) - moment D u q r n = (1/19)*drift D u (q (n+1)) := by
  let T : LightDeflection.Dynamic.Flyby.Bond :=
    fun i d => c19Weight d * flow (q (n+1)) i (nb i d)
  have rev : ∀ i d, T (nb i d) (c19Reverse d) = -T i d := by
    intro i d
    unfold T
    rw [weightBack,reverseSite,flowRev _ i,mul_neg]
  have symm : evenBond (fun i d => u i + u (nb i d)) := by
    intro i d
    simp only [reverseSite,add_comm]
  have z := bondInterior rev symm D
  simp only [LightDeflection.Dynamic.interior,Finset.sum_filter,Finset.sum_product] at z
  unfold moment
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub,excessStep b,mul_left_comm (u _) (1/19),← Finset.mul_sum]
  apply congrArg (fun t : ℝ => 1/19*t)
  rw [← sub_zero (drift D u _),← z,drift,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases m : nb i d ∈ D
  · simp only [m,ite_true,T]
    ring
  · simp [m,offLink b cover m]

def amount (A : Patch) (q r : ℕ → Q) := moment A (fun _ => 1) q r 0

def center (u : Shape) (A : Patch) (q r : ℕ → Q) (n : ℕ) :=
  moment (reach A n) u q r n / amount A q r

def accel (x : ℕ → ℝ) (n : ℕ) := (x (n+2) - 2*x (n+1) + x n) / H

theorem bodyVelocity (b : Dressed q r A) {n : ℕ} (cover : reach A (n+1) ⊆ D) (u : Shape) :
    center u A q r (n+1) - center u A q r n =
      (1/19)*drift D u (q (n+1)) / amount A q r := by
  have sub := (reachMono A (Nat.le_succ n)).trans cover
  rw [center,center,← fullMoment b cover,← fullMoment b sub,← sub_div,momentStep b sub]

/-- Exact nonlinear acceleration of the signed excess charge in a fixed chart. -/
theorem bodyAcceleration (b : Dressed q r A) (nz : amount A q r ≠ 0)
    {n : ℕ} (cover : reach A (n+2) ⊆ D) (u : Shape) :
    accel (center u A q r) n =
      (drift D u (q (n+2)) - drift D u (q (n+1))) / ((1/19)*amount A q r) := by
  have sub := (reachMono A (Nat.le_succ (n+1))).trans cover
  unfold accel H
  rw [show ∀ a b c : ℝ, a-2*b+c = (a-b)-(b-c) by intros; ring,
    bodyVelocity b cover,bodyVelocity b sub]
  field_simp

end LightDeflection.Matter
