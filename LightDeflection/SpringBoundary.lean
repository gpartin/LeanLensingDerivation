import LightDeflection.SidewaysPair
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem realSwap (a b : ℂ) : dotR a b = dotR b a := by
  simp [dotR,Complex.mul_re]
  ring

def shear (x : Layer) (d : C19Neighbor) : Bond := fun i e =>
  c19Weight e * (dotR (x (nb (nb i e) d)) (x i) -
    dotR (x (nb i e)) (x (nb i d)))

theorem shearReverse (x : Layer) (d : C19Neighbor) (i : CubicSite) (e : C19Neighbor) :
    shear x d (nb i e) (c19Reverse e) = -shear x d i e := by
  rw [shear,shear,weightBack,reverseSite,realSwap (x (nb i d)) (x (nb i e)),
    realSwap (x i) (x (nb (nb i e) d))]
  ring

theorem shearInside (x : Layer) (d : C19Neighbor) (D : Patch) :
    (∑ i ∈ D, ∑ e, shear x d i e) =
    ∑ i ∈ D, ∑ e, if nb i e ∈ D then 0 else shear x d i e := by
  have a := bondInterior (shearReverse x d) evenMass D
  rw [interior,Finset.sum_filter,Finset.sum_product] at a
  simp only [mass,one_mul] at a
  conv_rhs => rw [← zero_add (∑ i ∈ D, ∑ e, if nb i e ∈ D then 0 else shear x d i e),← a]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp [a]

theorem springBracket (x : Layer) (i : CubicSite) (d : C19Neighbor) :
    dotR (x i) (bonds (nb i d) x) - dotR (bonds i x) (x (nb i d)) =
      ∑ e, shear x d i e := by
  have h (v) (k : CubicSite) : dotR (bonds k x) v =
      ∑ e : C19Neighbor, c19Weight e * (dotR (x (nb k e)) v - dotR (x k) v) := by
    have a := resolveWork 0 v k x
    have b : dotR (0+2*bonds k x) v / 2 = dotR (bonds k x) v := by
      simp [dotR,Complex.mul_re]
      ring
    rw [b,show dotR 0 v = 0 by simp [dotR],zero_div,zero_add] at a
    exact a
  rw [realSwap, h,h,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [shear,commuteStep i d e,realSwap (x (nb i d)) (x i)]
  ring

def exposedShear (x : Layer) (d : C19Neighbor) (i : CubicSite) (e : C19Neighbor) :=
  if 2 ≤ depth (nb i e) ∧ depth (nb i e) < 4 then 0 else shear x d i e

variable (j : CubicSite) (s : ℝ) (n : ℕ)

theorem physicalBoundary (d : C19Neighbor) :
    let x := launchField j s (n+1)
    (∑ i ∈ slab j (n+1), ∑ e, shear x d i e) =
      ∑ i ∈ slab j (n+1), ∑ e, exposedShear x d i e := by
  dsimp only
  rw [shearInside]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : nb i e ∈ reach (tandem j) (n+2)
  · simp [exposedShear,slab,strip,h]
  · have a := Carrier.silent (setup j) s (N:=n+1) (smaller h) (n+1) le_rfl
    have b := Carrier.silent (setup j) s (N:=n+1) (around h d) (n+1) le_rfl
    simp [exposedShear,shear,launchField,a.1,b.1,dotR]

def boundaryDrive :=
  ∑ d, signedWeight d * ∑ i ∈ slab j (n+1), ∑ e,
    exposedShear (launchField j s (n+1)) d i e

theorem springBoundary :
    let x := launchField j s (n+1)
    pairing (slab j (n+1)) x (fun i => bonds i x) = boundaryDrive j s n := by
  dsimp only
  rw [pairing,Finset.sum_comm,boundaryDrive]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.mul_sum,← physicalBoundary]
  simp only [bracket,springBracket]

end LightDeflection.Dynamic.Flyby.Modes
