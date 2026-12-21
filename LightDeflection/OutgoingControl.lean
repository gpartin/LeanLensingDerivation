import LightDeflection.OutgoingMoment
import LightDeflection.GlobalLaunch
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (t : ℤ)

theorem centerEnergy (n : ℕ) : frontMoment j 0 t (inwardAxis j) n = 0 := by
  have e (k) : lit (setup j) 0 k = viewed (lateral j) (lit (setup j) 0 k) := by
    simpa only [lit,setup,pair,tandemSymmetry] using
      packetMirror exampleLaunch (Real.pi/3) (tandem j) (depth j)
        (b:=lateral j) (s:=0) (Or.inr rfl) k
  let q := lit (setup j) 0
  have h (k i) : Carrier.amp q k i = Carrier.amp q k (mirror (lateral j) i) :=
    congrArg (fun y : Q => y.chi i 0) (e k)
  have keep (i) : Carrier.energy q n i = Carrier.energy q n (mirror (lateral j) i) := by
    rw [Carrier.energy,Carrier.energy,← h n i,← h (n+1) i]
    congr 1
    apply Fintype.sum_equiv flipDir
    intro d
    rw [keepWeight,← mirroredNeighbor,← h n (nb i d),← h (n+1) (nb i d)]
  let w := fun i => if t ≤ depth i then inwardAxis j i * Carrier.energy q n i else 0
  have wide : frontMoment j 0 t (inwardAxis j) n = ∑ i ∈ cover j n, w i := by
    rw [frontMoment,downstream,Finset.sum_filter]
    have a : cloud j n ⊆ cover j n :=
      Finset.Subset.trans (reachMono _ (by omega : n+1 ≤ n+5)) Finset.subset_union_left
    apply Finset.sum_subset a
    intro i _ hi
    simp [Carrier.offEnergy (setup j) 0 (N:=n) hi]
  rw [wide]
  apply eq_zero_of_neg_eq
  conv_lhs => arg 1; arg 1; rw [← coverSym j n]
  rw [reflected,Finset.sum_image (Function.Involutive.injective
    (twice (lateral j))).injOn,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [w,inwardAxis,sameDepth,mirrorArm,← keep i]
  split <;> ring

theorem launchRear (hj : depth j + 2 < t) (r : Coordinate) :
    frontMoment j s t r 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨p,h⟩ := Finset.mem_filter.mp hi
  have w := narrow j (N:=1) p
  have := abs_nonneg (lateral i - lateral j)
  omega

theorem coastWork (r : Coordinate) : workMoment j s r 0 = 0 := by
  simp [workMoment,Carrier.exchange,firstForceZero,dotR]

theorem zeroWorkBias (n : ℕ) : correction j 0 t (inwardAxis j) n = 0 := by
  have z := frontLaw j 0 t _ _ (measureInward j) n
  simpa [centerEnergy,transportSum,noBias] using z.symm

end LightDeflection.Dynamic.Flyby.Modes
