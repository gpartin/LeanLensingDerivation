import LightDeflection.MatchCount
import LightDeflection.MatchPower
import LightDeflection.MatchFade
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- Work of the actual direct χ spring on the transverse component. -/
def springPay (n k z : ℕ) :=
  dotR (-depthLap (transC n (k+1)) z) (swing n k z)

def motionAt (n z k : ℕ) :=
  kinetic (transC n k z) (transC n (k+1) z) +
  kinetic (transP n k z) (transP n (k+1) z)

theorem paidStep (n k z : ℕ) :
    motionAt n z (k+1) - motionAt n z k = springPay n k z + siteWork n k z := by
  let q := planeHistory n
  let i := axisCell z
  let x := q (k+1)
  have a (j : ℕ) : transC n j z = Carrier.amp q j i := by
    simp [Carrier.amp,q,i,planeHistory,spread,axisDepth,transC,valueAt]
  have b (j : ℕ) : transP n j z = (q j).psi i 0 := by
    simp [q,i,planeHistory,spread,axisDepth,transP]
  have u : kinetic (Carrier.amp q (k+1) i) (Carrier.amp q (k+2) i) -
      kinetic (Carrier.amp q k i) (Carrier.amp q (k+1) i) =
      dotR (kickC (x.psi i) (x.chi i) (Dynamic.lap (W x) i) (Dynamic.lap x.chi i) 0)
        (dc q k i 0)/2 := by
    unfold Carrier.amp dc
    rw [show q (k+2) = advance Wave.tick (q k) x from forced (planeFree n) k]
    exact tickWork _ _ (kickC (x.psi i) (x.chi i) (Dynamic.lap (W x) i) (Dynamic.lap x.chi i) 0)
  have e : bonds i (fun j => x.chi j 0) = -depthLap (transC n (k+1)) z := by
    have t : bonds i (fun j => x.chi j 0) = -Dynamic.lap x.chi i 0 := by
      simp only [bonds,Dynamic.lap,scalarC19Laplacian,nb,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [t]
    simp only [x,q,i,planeHistory,spread,compress,slabLap,axisDepth,depthLap,transC,valueAt]
  have d : swing n k z = dc q k i 0 := by
    change transC n (k+2) z - transC n k z = _
    rw [a,a]; rfl
  have f (v w s : ℂ) : dotR (v+2*w) s/2 = dotR v s/2 + dotR w s := by
    simp [dotR,Complex.mul_re,Complex.mul_im]; ring
  rw [Carrier.kickSplit,e,f] at u
  have v := combinedWork n k i
  simp only [motionAt,a,b,springPay,d,siteWork]
  simp only [Carrier.exchange,psiMotion] at v
  unfold x q i at *
  linarith only [u,v]

theorem motionPos (n z k : ℕ) : 0 ≤ motionAt n z k := by
  unfold motionAt Dynamic.kinetic
  exact add_nonneg (div_nonneg (Complex.normSq_nonneg _) (by norm_num))
    (div_nonneg (Complex.normSq_nonneg _) (by norm_num))

end LightDeflection.Receiver
