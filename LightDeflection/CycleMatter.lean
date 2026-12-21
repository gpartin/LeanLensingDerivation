import LightDeflection.SupplyJoint
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem actualMatter (n k z : ℕ) :
    stiffP n (k+1) (k+1) z =
      361 * (2 * transP n (k+1) z - transP n k z - transP n (k+2) z) := by
  have e := (planeNext n k (axisCell z)).2
  have a : onP (planeHistory n (k+1)) (axisCell z) 0 =
      (↑(-loadP n (k+1) z):ℂ) * (planeHistory n (k+1)).psi (axisCell z) 0 := rfl
  have c (l : ℕ) : (planeHistory n l).chi (axisCell z) 2 = axisC n l z := by
    simp [planeHistory,spread,axisDepth,axisC]
  have p (l : ℕ) : (planeHistory n l).psi (axisCell z) 0 = transP n l z := by
    simp [planeHistory,spread,axisDepth,transP]
  simp only [plainP,shiftArea,springArea,a,c,p,show Wave.tick = 1/19 by rfl] at e
  unfold stiffP
  push_cast at e ⊢
  linear_combination 361*e

def phaseEnd (q u v : ℂ) :=
  361/2 * ((1-q).re * (Complex.normSq u + Complex.normSq v) - 2 * dotR v ((1-q)*u))

theorem endpointStep (q a b c f : ℂ) (h : f = 361*(2*b-a-c)) :
    (dotR f a - dotR f c - (dotR f (q*a) - dotR f (star q*c)))/2 =
      phaseEnd q b c - phaseEnd q a b := by
  rw [h]
  simp [phaseEnd,dotR,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem rawFlux (q : ℂ) (n k z : ℕ) :
    let f := stiffP n (k+1) (k+1) z
    let t := stiffC n (k+1) (k+1) z
    let a := transP n k z
    let b := transP n (k+1) z
    let c := transP n (k+2) z
    siteWork n k z =
      (dotR t (transC n k z) + dotR f (q*a))/2 -
      (dotR t (transC n (k+2) z) + dotR f (star q*c))/2 +
      (phaseEnd q b c - phaseEnd q a b) := by
  intro f t a b c
  rw [actualWork,actionPair,actionPair]
  unfold f t a b c
  linarith only [endpointStep q _ _ _ _ (actualMatter n k z)]

end LightDeflection.Receiver
