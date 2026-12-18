import LightDeflection.GlobalDecision
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def apertureMass (t : ℤ) (i : CubicSite) :=
  ∑ d : C19Neighbor, if t ≤ depth (nb i (c19Reverse d)) then c19Weight d / 4 else 0

theorem apertureSym (t b : ℤ) (i : CubicSite) :
    apertureMass t (mirror b i) = apertureMass t i := by
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  rw [(flipFacts d).2.2,← mirroredNeighbor,sameDepth,keepWeight]

theorem apertureOff (t : ℤ) (i : CubicSite) (h : depth i + 2 < t) :
    apertureMass t i = 0 := by
  apply Finset.sum_eq_zero
  intro d _
  have r := (LightDeflection.Dynamic.bounds (c19Reverse d)).2.1
  exact ite_eq_right (by rw [stepDepth]; omega)

theorem apertureNonneg (t : ℤ) (i : CubicSite) : 0 ≤ apertureMass t i := by
  apply Finset.sum_nonneg
  intro d _
  split
  · unfold c19Weight; split <;> norm_num
  · exact le_rfl

theorem aperturePos (t : ℤ) (i : CubicSite) (h : t ≤ depth i + 2) :
    0 < apertureMass t i := by
  apply Finset.sum_pos'
  · intro d _
    split
    · unfold c19Weight; split <;> norm_num
    · exact le_rfl
  · refine ⟨14,Finset.mem_univ _,?_⟩
    have a : t ≤ depth (nb i (c19Reverse 14)) := by
      change t ≤ depth (lead i)
      rw [leadDepth]; exact h
    rw [ite_eq_left a]
    norm_num [c19Weight]

def readArm (j : CubicSite) (t : ℤ) (i : CubicSite) :=
  if t ≤ depth i then inwardAxis j i else 0

theorem sumReadArm (j : CubicSite) (t : ℤ) (i : CubicSite) :
    (∑ d, readArm j t (nb i (c19Reverse d)) * (c19Weight d / 4)) =
      inwardAxis j i * apertureMass t i := by
  let f := fun d : C19Neighbor => if t ≤ depth (nb i (c19Reverse d)) then
    sideways (c19Reverse d) * (c19Weight d/4) else 0
  have z : ∑ d, f d = 0 := by
    apply eq_zero_of_neg_eq
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv flipDir
    intro d
    have g : depth (nb i (c19Reverse (flipDir d))) = depth (nb i (c19Reverse d)) := by
      rw [(flipFacts d).2.2,stepDepth,stepDepth,← rise,← rise,(flipFacts _).1]
    simp only [f,g]
    simp only [(flipFacts d).2.2,Links.sideFlip,keepWeight]
    split <;> ring
  rw [apertureMass,Finset.mul_sum]
  have aux : ∀ r : ℝ, r + ∑ d, f d = r := fun r => by rw [z,add_zero]
  refine Eq.trans ?_ (aux _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have g := measureInward j i (c19Reverse d)
  simp only [readArm,f]
  split
  · rw [← g]; ring
  · ring

variable (j : CubicSite) (s : ℝ) (n : ℕ)
def layersPower (i : CubicSite) :=
  Complex.normSq (launchField j s n i) + Complex.normSq (launchField j s (n+1) i)

theorem noseRead (t : ℤ) (ht : depth j + 2*(n:ℤ) ≤ t) (i : CubicSite) :
    readArm j t i * Carrier.energy (lit (setup j) s) n i =
    ∑ d, readArm j t i * (c19Weight d/4) * layersPower j s n (nb i d) := by
  by_cases h : readArm j t i = 0
  · simp [h]
  have off : i ∉ reach (tandem j) n := by
    intro hi
    apply h
    rw [readArm]
    split
    next z =>
      have r := narrow j hi
      have a := le_abs_self (lateral i - lateral j)
      have b := neg_le_abs (lateral i - lateral j)
      have eq : lateral i = lateral j := by omega
      simp [inwardAxis,arm,eq]
    · rfl
  have a := Carrier.silent (setup j) s (N:=n) off n le_rfl
  simp only [Carrier.energy,Carrier.linkEnergy,a.1,a.2,sub_zero,map_zero,mul_zero,
    zero_add,Finset.mul_sum,layersPower,launchField]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem shellLaw (t : ℤ) (ht : depth j + 2*(n:ℤ) ≤ t) :
    frontMoment j s t (inwardAxis j) n =
    ∑ i ∈ cover j n, inwardAxis j i * apertureMass t i * layersPower j s n i := by
  let D := cover j n
  have inc : cloud j n ⊆ D :=
    Finset.Subset.trans (reachMono _ (by omega : n+1 ≤ n+5)) Finset.subset_union_left
  have wide : frontMoment j s t (inwardAxis j) n =
      ∑ i ∈ D, readArm j t i * Carrier.energy (lit (setup j) s) n i := by
    simp only [frontMoment,downstream,Finset.sum_filter,readArm,ite_mul,zero_mul]
    apply Finset.sum_subset inc
    intro i _ hi
    simp [Carrier.offEnergy (setup j) s (N:=n) hi]
  rw [wide]
  simp_rw [noseRead j s n t ht,← sumReadArm,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm (s:=cover j n)]
  apply Finset.sum_congr rfl
  intro d _
  let g := fun i => readArm j t (nb i (c19Reverse d)) * (c19Weight d / 4) * layersPower j s n i
  have z (i) (hi : i ∉ reach (tandem j) n) : g i = 0 := by
    have a := Carrier.silent (setup j) s (N:=n) hi n le_rfl
    simp [g,layersPower,launchField,a.1,a.2]
  simpa only [g,reverseSite,D] using fullShift g _ D z inc d

end LightDeflection.Dynamic.Flyby.Modes
