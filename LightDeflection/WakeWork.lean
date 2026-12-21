import LightDeflection.WakeStep
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def psiMotion (q : History) (k : ℕ) (i : CubicSite) :=
  kinetic ((q k).psi i 0) ((q (k+1)).psi i 0)

def jointEnergy (q : History) (k : ℕ) (i : CubicSite) :=
  Carrier.energy q k i + psiMotion q k i

def jointWork (q : History) (k : ℕ) (i : CubicSite) :=
  let x := q (k+1)
  let u := dc q k i 0
  let v := (q (k+2)).psi i 0 - (q k).psi i 0
  (dotR (onC x i 0) u + dotR (onP x i 0) v +
    dotR (areaScalar x i) (x.psi i 2*u - x.chi i 2*v))/2

theorem pairWork (a b r p g u v : ℂ) :
    dotR (a+star p*g) u/2 + dotR (b-star r*g) v/2 =
    (dotR a u + dotR b v + dotR g (p*u - r*v))/2 := by
  simp [dotR,Complex.mul_re,Complex.mul_im]
  ring

theorem combinedWork (n k : ℕ) (i : CubicSite) :
    let q := planeHistory n
    Carrier.exchange q k i + (psiMotion q (k+1) i - psiMotion q k i) =
      jointWork q k i := by
  intro q
  let x := q (k+1)
  have v := planarRun n (k+1) (depth i)
  obtain ⟨a,b⟩ := areaPair x i v.1 v.2
  have f : Carrier.forcing x i = onC x i 0 + star (x.psi i 2)*areaScalar x i := by
    rw [Carrier.kickSplit,springC] at a
    linear_combination a
  have r : psiMotion q (k+1) i - psiMotion q k i =
      dotR (kickP (x.psi i) (x.chi i) (lap (W x) i) 0)
        ((q (k+2)).psi i 0 - (q k).psi i 0)/2 := by
    unfold psiMotion
    rw [show q (k+2) = advance Wave.tick (q k) x from forced (planeFree n) k]
    exact tickWork _ _ (kickP (x.psi i) (x.chi i) (lap (W x) i) 0)
  rw [r,b,Carrier.exchange]
  unfold x at f
  rw [f]
  exact pairWork _ _ _ _ _ _ _

theorem jointStep (n k z : ℕ) :
    let q := planeHistory n
    let i := axisCell z
    jointEnergy q (k+1) i - jointEnergy q k i =
      jointWork q k i + (through n k z - through n k (z+1)) := by
  intro q i
  have b := Carrier.balance (planeFree n) k i
  have h : (∑ d, Carrier.flow q k i d) = through n k z - through n k (z+1) := by
    rw [← axisDepth z]
    exact divergence n k i
  unfold jointEnergy
  have w := combinedWork n k i
  unfold q at *
  linarith only [b,h,w]

end LightDeflection.Receiver
