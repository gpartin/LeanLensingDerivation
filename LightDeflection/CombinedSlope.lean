import LightDeflection.GlobalDecision
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable (j : CubicSite)

theorem smoothField (n : ℕ) (i : CubicSite) :
    DifferentiableAt ℝ (fun s => launchField j s n i) 0 :=
  (packetSmooth exampleLaunch (Real.pi/3) (tandem j) (depth j) n).1 i 0

theorem smoothEnergy (n : ℕ) (i : CubicSite) :
    DifferentiableAt ℝ (fun s => Carrier.energy (lit (setup j) s) n i) 0 := by
  have h (k l) : DifferentiableAt ℝ (fun s => Carrier.amp (lit (setup j) s) k l) 0 :=
    smoothField j k l
  simp only [Carrier.energy,Carrier.linkEnergy,Complex.normSq_apply]
  fun_prop

theorem smoothMoment (t : ℤ) (r : Coordinate) (n : ℕ) :
    DifferentiableAt ℝ (fun s => frontMoment j s t r n) 0 := by
  unfold frontMoment
  apply DifferentiableAt.fun_sum
  intro i _
  exact (smoothEnergy j n i).const_mul _

theorem commonLayer (s : ℝ) :
    launchField j s 2 = launchField j 0 2 := by
  have eq (u : ℝ) (i : CubicSite) : increment j u 0 i =
      (Wave.tick:ℂ)^2 * (0 + 2*bonds i (launchField j u 1)) := by
    rw [← firstForceZero j u i]
    rfl
  funext i
  rw [nativeStep j s i 0,nativeStep j 0 i 0,eq,eq,
    identicalStart j s 0 (.inl rfl),identicalStart j s 1 (.inr rfl)]

theorem straightStart (s : ℝ) (t : ℤ) :
    frontMoment j s t (inwardAxis j) 1 = 0 := by
  rw [← centerEnergy j t 1,frontMoment,frontMoment]
  apply Finset.sum_congr rfl
  intro i _
  have e (k) (l) : Carrier.amp (lit (setup j) k) 1 l = launchField j 0 1 l :=
    congrFun (identicalStart j k 1 (.inr rfl)) l
  have g (k) (l) : Carrier.amp (lit (setup j) k) 2 l = launchField j 0 2 l :=
    congrFun (commonLayer j k) l
  simp only [Carrier.energy,e,g]

variable (cut : ℕ → ℤ) (n : ℕ)
def lateralSlope := deriv (fun s => frontMoment j s (cut n) (inwardAxis j) n) 0

theorem combinedSlope :
    HasDerivAt (fun s => excess j s cut 0 n) (lateralSlope j cut n) 0 := by
  simp only [exactExcess,zero_mul,sub_zero,beamMoment]
  exact (smoothMoment j _ _ n).hasDerivAt

theorem angleSlope (hn : 0 < n) (near : depth j < cut n) (far : cut n ≤ depth j + 2*(n:ℤ)) :
    HasDerivAt (fun s => heading j s cut n)
      (lateralSlope j cut n / frontMoment j 0 (cut n) (ahead j) n) 0 := by
  have pos := (strictlyForward j environment.self_of_nhds.1 hn near far).2
  have h := (smoothMoment j (cut n) (inwardAxis j) n).hasDerivAt.div
    (smoothMoment j (cut n) (ahead j) n).hasDerivAt pos.ne'
  simp only [centerEnergy,zero_mul,sub_zero] at h
  unfold heading beamMoment lateralSlope
  convert h using 1
  field_simp

end LightDeflection.Dynamic.Flyby.Modes
