import LightDeflection.SpringBoundary
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def localRate (q : Q) (i : CubicSite) :=
  -(density (q.psi i) + 3*(density (q.chi i)-361)^5/19^8)

def tilt (q : Q) (i : CubicSite) (d : C19Neighbor) :=
  (localRate q (nb i d) - localRate q i) * dotR (q.chi i 0) (q.chi (nb i d) 0)

theorem splitLocal (q : Q) (i : CubicSite) (d : C19Neighbor) :
    bracket (fun l => q.chi l 0) (Carrier.forcing q) i d =
    tilt q i d + bracket (fun l => q.chi l 0) (areaTerm q) i d := by
  have e (l) : Carrier.forcing q l = (localRate q l:ℂ) * q.chi l 0 + areaTerm q l := rfl
  simp only [bracket,tilt,e]
  simp [dotR,Complex.mul_re,Complex.mul_im]
  ring

theorem bracketUpdate (x y : Layer) (i : CubicSite) (d : C19Neighbor) :
    bracket x (fun l => (Wave.tick:ℂ)^2 * (y l + 2*bonds l x)) i d =
      Wave.tick^2 * (bracket x y i d + 2*bracket x (fun l => bonds l x) i d) := by
  simp [bracket,dotR,Complex.mul_re,Complex.mul_im,pow_two]
  ring

variable (j : CubicSite) (s : ℝ) (n : ℕ)

def restoringDrive :=
  let q := lit (setup j) s (n+1)
  ∑ i ∈ slab j (n+1), ∑ d, signedWeight d * tilt q i d

def couplingDrive :=
  pairing (slab j (n+1)) (launchField j s (n+1)) (areaTerm (lit (setup j) s (n+1)))

def netDrive := Wave.tick^2 *
  (restoringDrive j s n + couplingDrive j s n + 2*boundaryDrive j s n)

theorem driveLaw :
    sidewaysPair j s (n+1) - sidewaysPair j s n = netDrive j s n := by
  rw [pairChange,netDrive,← springBoundary]
  simp only [pairing,restoringDrive,couplingDrive,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  let q := lit (setup j) s (n+1)
  let x : Layer := fun l => q.chi l 0
  have r := bracketUpdate x (Carrier.forcing q) i d
  rw [show bracket x (Carrier.forcing q) i d = _ from splitLocal q i d] at r
  change signedWeight d * bracket x (fun l => (Wave.tick:ℂ)^2 *
    (Carrier.forcing q l + 2*bonds l x)) i d = _
  rw [r]
  change _ = Wave.tick^2 * (signedWeight d * tilt q i d +
    signedWeight d * bracket x (areaTerm q) i d +
    2 * (signedWeight d * bracket x (fun l => bonds l x) i d))
  ring

end LightDeflection.Dynamic.Flyby.Modes
