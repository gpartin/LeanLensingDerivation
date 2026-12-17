import LightDeflection.Screen
import LightDeflection.Inference
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def outerThree : Finset C19Neighbor := {2,7,9}
def six : Finset C19Neighbor := Finset.univ.filter (fun d => rise d = 1)
def screen (j : CubicSite) : Patch := six.image (endSite j)

theorem outerFacts {d : C19Neighbor} (hd : d ∈ outerThree) :
    rise d = 1 ∧ skew d = 1 := by
  have t : ∀ v, v ∈ outerThree → rise v = 1 ∧ skew v = 1 := by decide
  exact t d hd

theorem pairSix (f : C19Neighbor → ℝ) :
    ∑ d ∈ six, f d = ∑ d ∈ outerThree, (f d + f (flipDir d)) := by
  have eq : six = outerThree ∪ outerThree.image flipDir := by decide
  have dis : Disjoint outerThree (outerThree.image flipDir) := by decide
  rw [eq,Finset.sum_union dis,Finset.sum_image flipDir.injective.injOn,Finset.sum_add_distrib]

theorem endInjective (j : CubicSite) : Function.Injective (endSite j) :=
  fun _ _ h => uniqueOffset _ _ _ h

def monitor (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite)
    (axis : C19Neighbor → ℝ) (s : ℝ) :=
  contrast a e A (depth j) s (screen j) 2 0 axis

theorem monitorSum (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite)
    (axis : C19Neighbor → ℝ) (s : ℝ) :
    monitor a e A j axis s = ∑ d ∈ six, single a e A j d axis s := by
  simp only [monitor,single,transverseOnly,window,screen,
    Finset.sum_image (endInjective j).injOn,Finset.sum_singleton]
  rw [Finset.sum_comm]

def unitScale (a : Launch) := (2/361:ℝ)^2 * a.amp^2 / 361

theorem unitPos (a : Launch) : 0 < unitScale a := by
  have := a.lit
  unfold unitScale
  positivity

theorem strength (a : Launch) (e : ℝ) (j : CubicSite) (d : C19Neighbor) :
    factor (c19Weight d) (headAmp a e j) = unitScale a * (c19Weight d)^2 := by
  rw [factor,headAmp,Complex.normSq_mul,(launchData a e j).1,Complex.normSq_eq_norm_sq,gainNorm,unitScale]
  ring

def lateralRate (j : CubicSite) := ∑ d ∈ outerThree,
  c19Weight d ^ 2 * (viaRate j d - viaRate j (flipDir d))

theorem inwardRate {j : CubicSite} (hj : 2 ≤ lateral j) : lateralRate j < 0 := by
  apply Finset.sum_neg
  · intro d hd
    have pos : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos pos)
      (sub_neg.mpr (closerWins (j:=j) (by omega) (outerFacts hd).2))
  · exact ⟨2,by decide⟩

def pairSide (j : CubicSite) (d : C19Neighbor) (s : ℝ) :=
  c19Weight d ^ 2 * (via j d s - via j (flipDir d) s)

theorem screenLaw (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite} (h : isolated A j) :
    monitor a e A j sideways =ᶠ[𝓝 0] fun s => unitScale a * ∑ d ∈ outerThree, pairSide j d s := by
  filter_upwards [environment] with s hs
  rw [monitorSum,pairSix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨u,v⟩ := outerFacts hd
  rw [(sensor a e h hs.1 u).1,(sensor a e h hs.1 ((flipFacts d).1.trans u)).1,
    (flipFacts d).2.1,v,strength,strength,keepWeight,pairSide]
  push_cast
  ring

theorem originReadings (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite} (h : isolated A j) :
    monitor a e A j sideways 0 = 0 ∧
    monitor a e A j forward 0 = unitScale a * (36 * ambientWork) := by
  constructor
  · exact (screenLaw a e h).self_of_nhds.trans (by simp [pairSide,viaBase])
  · have wt : ∑ d ∈ six, c19Weight d ^ 2 = 12 := by
      rw [pairSix]
      simp only [keepWeight]
      norm_num [outerThree,c19Weight]
    rw [monitorSum]
    calc
      _ = ∑ d ∈ six, (c19Weight d)^2 * (unitScale a * (3*ambientWork)) := by
        apply Finset.sum_congr rfl
        intro d hd
        have r := (Finset.mem_filter.mp hd).2
        rw [(sensor a e h environment.self_of_nhds.1 r).2,viaBase,workBase,strength]
        ring
      _ = _ := by rw [← Finset.sum_mul,wt]; ring

theorem sideDerivative (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}
    (h : isolated A j) (hj : 2 ≤ lateral j) :
    HasDerivAt (monitor a e A j sideways) (unitScale a * lateralRate j) 0 := by
  have r (d : C19Neighbor) (hd : d ∈ outerThree) : HasDerivAt (pairSide j d)
      (c19Weight d ^ 2 * (viaRate j d - viaRate j (flipDir d))) 0 := by
    have k := (outerFacts hd).1
    exact ((viaDerivative hj k).sub (viaDerivative hj ((flipFacts d).1.trans k))).const_mul _
  exact ((HasDerivAt.fun_sum r).const_mul (unitScale a)).congr_of_eventuallyEq (screenLaw a e h)

end LightDeflection.Dynamic
