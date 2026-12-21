import LightDeflection.DriveRemainder
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev Axis := C19Neighbor → ℝ

def beamWeight (a : Axis) (d : C19Neighbor) := a d * c19Weight d / 4

def projection (a : Axis) (D : Patch) (x y : Layer) :=
  ∑ i ∈ D, ∑ d, beamWeight a d * bracket x y i d

variable (j : CubicSite) (s : ℝ) (a : Axis)

def cloud (j : CubicSite) (n : ℕ) := reach (tandem j) (n+1)

def momentum (n : ℕ) := projection a (cloud j n) (launchField j s n) (launchField j s (n+1))

theorem extendMomentum (n m : ℕ) (le : n ≤ m) :
    momentum j s a n = projection a (cloud j m) (launchField j s n) (launchField j s (n+1)) := by
  apply Finset.sum_subset (reachMono (tandem j) (show n+1 ≤ m+1 by omega))
  intro i _ hi
  have z := Carrier.silent (setup j) s (N:=n+1) hi n (by omega)
  simp [bracket,launchField,z.1,z.2,dotR]

theorem stepMomentum (n : ℕ) :
    momentum j s a (n+1) - momentum j s a n =
      projection a (cloud j (n+1)) (launchField j s (n+1)) (increment j s n) := by
  rw [extendMomentum j s a n (n+1) (by omega),momentum,projection,projection,projection]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  simp [bracket,nativeStep,dotR,Complex.mul_re]
  ring

theorem noSpringImpulse (n : ℕ) :
    let x := launchField j s (n+1)
    projection a (cloud j (n+1)) x (fun i => bonds i x) = 0 := by
  dsimp only
  rw [projection,Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  simp only [← Finset.mul_sum,bracket,springBracket,shearInside]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro e _
  split
  · rfl
  next h =>
    have u := Carrier.silent (setup j) s (N:=n+1) (smaller h) (n+1) le_rfl
    have v := Carrier.silent (setup j) s (N:=n+1) (around h d) (n+1) le_rfl
    simp [shear,launchField,u.1,v.1,dotR]

def transfer (n : ℕ) :=
  let q := lit (setup j) s (n+1)
  Wave.tick^2 * (∑ i ∈ cloud j (n+1), ∑ d, beamWeight a d *
    (tilt q i d + bracket (launchField j s (n+1)) (areaTerm q) i d))

theorem transferLaw (n : ℕ) :
    momentum j s a (n+1) - momentum j s a n = transfer j s a n := by
  rw [stepMomentum,transfer]
  have z := noSpringImpulse j s a n
  dsimp only at z ⊢
  have aux (b : ℝ) : b = b + 2 * projection a (cloud j (n+1)) (launchField j s (n+1))
      (fun i => bonds i (launchField j s (n+1))) := by rw [z]; ring
  conv_rhs => arg 2; apply aux
  simp only [projection,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  let q := lit (setup j) s (n+1)
  let x : Layer := fun l => q.chi l 0
  have r := bracketUpdate x (Carrier.forcing q) i d
  rw [show bracket x (Carrier.forcing q) i d = _ from splitLocal q i d] at r
  change beamWeight a d * bracket x (fun l => (Wave.tick:ℂ)^2 *
    (Carrier.forcing q l + 2*bonds l x)) i d = _
  rw [r]
  change _ = Wave.tick^2 * (beamWeight a d * (tilt q i d +
    bracket x (areaTerm q) i d) + 2 * (beamWeight a d * bracket x (fun l => bonds l x) i d))
  ring

theorem globalImpulse (n : ℕ) :
    momentum j s a n = momentum j s a 0 + ∑ k ∈ Finset.range n, transfer j s a k := by
  simp_rw [← transferLaw]
  rw [Finset.sum_range_sub]
  ring

end LightDeflection.Dynamic.Flyby.Modes
