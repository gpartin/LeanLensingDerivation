import LightDeflection.SiteLedger
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def loading (q : History) (k : ℕ) (i : CubicSite) :=
  density ((q k).psi i) + 3*(density ((q k).chi i)-361)^5/19^8

def areaPush (q : History) (k : ℕ) (i : CubicSite) :=
  ((2/361:ℝ):ℂ) * adj ((q k).psi i) (lap (W (q k)) i) 0

def overlap (q : History) (k : ℕ) (i : CubicSite) :=
  dotR (Carrier.amp q k i) (Carrier.amp q (k+1) i) / 2

def reserve (q : History) (k : ℕ) (i : CubicSite) :=
  loading q k i * overlap q k i

def shiftWork (q : History) (k : ℕ) (i : CubicSite) :=
  (loading q (k+1) i - loading q k i) * overlap q k i

def areaWork (q : History) (k : ℕ) (i : CubicSite) :=
  dotR (areaPush q (k+1) i) (dc q k i 0) / 2

theorem conversion (q : History) (k : ℕ) (i : CubicSite) :
    Carrier.exchange q k i = shiftWork q k i + areaWork q k i -
      (reserve q (k+1) i - reserve q k i) := by
  have f : Carrier.forcing (q (k+1)) i =
      -(loading q (k+1) i:ℂ) * Carrier.amp q (k+1) i + areaPush q (k+1) i := by
    simp only [Carrier.forcing,onC,Complex.ofReal_neg,loading,Carrier.amp,areaPush]
  rw [Carrier.exchange,f]
  simp [shiftWork,reserve,areaWork,overlap,dotR,dc,Carrier.amp,Complex.mul_re]
  ring

theorem conversionSum (q : History) (N : ℕ) (i : CubicSite) :
    (∑ k ∈ Finset.range N, Carrier.exchange q k i) =
      (∑ k ∈ Finset.range N, (shiftWork q k i + areaWork q k i)) -
      (reserve q N i - reserve q 0 i) := by
  simp_rw [conversion]
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => reserve q k i)]

def exchangeCost (q : History) (k : ℕ) (i : CubicSite) :=
  (Complex.normSq (Carrier.forcing (q (k+1)) i) + Complex.normSq (dc q k i 0))/4

theorem workBound (q : History) (k : ℕ) (i : CubicSite) :
    |Carrier.exchange q k i| ≤ exchangeCost q k i := by
  suffices h : ∀ u v : ℂ, |dotR u v / 2| ≤ (Complex.normSq u + Complex.normSq v)/4 from h _ _
  intro u v
  rw [abs_le]
  simp [dotR,Complex.mul_re,Complex.normSq_apply]
  constructor <;> nlinarith [sq_nonneg (u.re+v.re),sq_nonneg (u.im+v.im),
    sq_nonneg (u.re-v.re),sq_nonneg (u.im-v.im)]

end LightDeflection.Receiver
