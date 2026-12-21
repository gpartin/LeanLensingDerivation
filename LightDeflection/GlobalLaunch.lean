import LightDeflection.GlobalImpulse
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ)

theorem noBias (n : ℕ) : momentum j 0 sideways n = 0 := by
  have e (k) : lit (setup j) 0 k = viewed (lateral j) (lit (setup j) 0 k) := by
    simpa only [lit,setup,pair,tandemSymmetry] using
      packetMirror exampleLaunch (Real.pi/3) (tandem j) (depth j)
        (b:=lateral j) (s:=0) (Or.inr rfl) k
  have h (k i) : launchField j 0 k i = launchField j 0 k (mirror (lateral j) i) :=
    congrArg (fun y : Q => y.chi i 0) (e k)
  let D := cover j n
  have wide : momentum j 0 sideways n = pairing D (launchField j 0 n) (launchField j 0 (n+1)) := by
    have a : reach (tandem j) (n+1) ⊆ cover j n :=
      Finset.Subset.trans (reachMono _ (by omega : n+1 ≤ n+5)) Finset.subset_union_left
    change pairing (cloud j n) _ _ = _
    apply Finset.sum_subset a
    intro i _ off
    have b := Carrier.silent (setup j) 0 (N:=n+1) off n (by omega)
    simp [bracket,launchField,b.1,b.2,dotR]
  have sym : reflected (lateral j) D = D := coverSym j n
  rw [wide]
  apply eq_zero_of_neg_eq
  conv_lhs => arg 1; arg 1; rw [← sym]
  rw [pairing,pairing,reflected,Finset.sum_image (Function.Involutive.injective
    (twice (lateral j))).injOn,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  rw [signedWeight,signedWeight,Links.sideFlip,keepWeight,bracket,bracket,← mirroredNeighbor,
    ← h n i,← h (n+1) i,← h n (nb i d),← h (n+1) (nb i d)]
  ring


theorem identicalStart (n : ℕ) (h : n = 0 ∨ n = 1) :
    launchField j s n = launchField j 0 n := by
  funext i
  have z (u k) := (gravityAxial u k i).1
  rcases h with rfl|rfl <;> by_cases hi : depth i ≤ depth j <;>
    simp [launchField,Carrier.amp,lit,setup,pair,packet,cross,evolve,join,hi,z]

theorem firstForceZero (i : CubicSite) :
    Carrier.forcing (lit (setup j) s 1) i = 0 := by
  let q := lit (setup j) s 1
  have flat : W q = 0 := (initial exampleLaunch (Real.pi/3) (tandemTip j) s).flat
  by_cases hi : depth i ≤ depth j
  · apply Carrier.vacuum
    · simp [lit,setup,pair,packet,cross,evolve,join,source,prepared,hi]
      rfl
    · by_cases ha : i ∈ tandem j
      · simp only [lit,setup,pair,packet,cross,evolve,join,source,prepared,hi,ha,beam,ite_true]
        exact Wave.carrier_density (mode exampleLaunch) _
      · norm_num [lit,setup,pair,packet,cross,evolve,join,source,prepared,hi,ha,vacuum,density,Fin.sum_univ_three,Complex.normSq_apply]
  · have hz : q.chi i 0 = 0 := by
      simpa [q,lit,setup,pair,packet,cross,evolve,join,hi] using (gravityAxial s 1 i).1
    change Carrier.forcing q i = _
    simp [Carrier.forcing,flat,onC,hz,adj,lap,scalarC19Laplacian]

theorem coast (a : Axis) : momentum j s a 1 = momentum j s a 0 := by
  apply sub_eq_zero.mp
  rw [transferLaw,transfer]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro d _
  let q := lit (setup j) s 1
  change beamWeight a d * (tilt q i d + bracket (fun k => q.chi k 0) (areaTerm q) i d) = 0
  rw [← splitLocal]
  simp [bracket,q,firstForceZero,dotR]

theorem inwardImpulse (n : ℕ) :
    momentum j s sideways n = ∑ k ∈ Finset.range n, transfer j s sideways k := by
  have eq : momentum j s sideways 0 = momentum j 0 sideways 0 := by
    rw [momentum,identicalStart j s 0 (.inl rfl),identicalStart j s 1 (.inr rfl)]
    rfl
  rw [globalImpulse,eq,noBias,zero_add]

end LightDeflection.Dynamic.Flyby.Modes
