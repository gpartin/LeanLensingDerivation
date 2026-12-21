import LightDeflection.CycleDrive
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def axisKick (n k z : ℕ) (c : Bool) : ℂ :=
  let y := planeHistory n (k+1)
  let i := axisCell z
  let g := Dynamic.lap (W y) i
  if c then kickC (y.psi i) (y.chi i) g (Dynamic.lap y.chi i) 2
  else kickP (y.psi i) (y.chi i) g 2

def axialInput (n z : ℕ) (c : Bool) (k : ℕ) : ℂ :=
  let w := if c then alpha else beta
  let x := if c then axisC n (k+1) z else axisP n (k+1) z
  (2-(w+star w))*x + (Wave.tick:ℂ)^2 * axisKick n k z c

theorem axisDrives (n z : ℕ) :
    axialInput n z true = restoringInput alpha (fun k => axisC n k z) ∧
    axialInput n z false = restoringInput beta (fun k => axisP n k z) := by
  let q := planeHistory n
  let i := axisCell z
  have a (l : ℕ) : axisC n l z = (q l).chi i 2 := by
    simp [q,i,axisC,planeHistory,spread,axisDepth]
  have b (l : ℕ) : axisP n l z = (q l).psi i 2 := by
    simp [q,i,axisP,planeHistory,spread,axisDepth]
  have e (k : ℕ) : q (k+2) = advance Wave.tick (q k) (q (k+1)) := forced (planeFree n) k
  constructor <;> funext k
  · simp only [axialInput,restoringInput,a,e k,advance,advanceRow,axisKick,ite_true]
    unfold q i
    ring
  · simp only [axialInput,restoringInput,b,e k,advance,advanceRow,axisKick,Bool.false_eq_true,ite_false]
    unfold q i
    ring

theorem axialVariation (n z : ℕ) (v : ℂ) {m N : ℕ} (h : m ≤ N) :
    ‖star alpha-v‖ * ‖alpha^N*slipC n N z - alpha^m*slipC n m z‖ ≤
      variation v (axialInput n z true) m N ∧
    ‖star beta-v‖ * ‖beta^N*slipP n N z - beta^m*slipP n m z‖ ≤
      variation v (axialInput n z false) m N := by
  rw [(axisDrives n z).1,(axisDrives n z).2]
  exact ⟨slipAbel _ reference_rotors.1 (fun k => axisC n k z) _ h,
    slipAbel _ reference_rotors.2.1 (fun k => axisP n k z) _ h⟩

end LightDeflection.Receiver
