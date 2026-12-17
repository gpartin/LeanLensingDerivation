import LightDeflection.GreenOrder
import LightDeflection.TipMeter
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def rise (d : C19Neighbor) := c19Coord 1 d+c19Coord 2 d
def skew (d : C19Neighbor) := c19Coord 1 d-c19Coord 2 d
def lead (j : CubicSite) := nb j 17
def endSite (j : CubicSite) (d : C19Neighbor) := nb (lead j) d

theorem leadDepth (j : CubicSite) : depth (lead j) = depth j+2 := by
  rw [lead,stepDepth]; rfl

theorem endDepth (j : CubicSite) {d : C19Neighbor} (hd : rise d = 1) :
    depth (endSite j d) = depth j+3 := by
  rw [endSite,stepDepth,leadDepth,← rise,hd]; omega

theorem lateralStep (j : CubicSite) (d : C19Neighbor) :
    lateral (nb j d) = lateral j + skew d := by
  simp only [lateral,stepAt,skew]; ring

theorem commuteStep (j : CubicSite) (d t : C19Neighbor) :
    nb (nb j d) t = nb (nb j t) d := by
  funext k
  simp only [stepAt]; ring

theorem uniqueOffset (j : CubicSite) (u v : C19Neighbor)
    (eq : nb j u = nb j v) : u = v := by
  have h : ∀ d t : C19Neighbor, c19Coord 0 d = c19Coord 0 t →
      c19Coord 1 d = c19Coord 1 t → c19Coord 2 d = c19Coord 2 t → d = t := by decide
  have e (k) : c19Coord k u = c19Coord k v :=
    add_left_cancel (show j k + c19Coord k u = j k + c19Coord k v from congrFun eq k)
  exact h _ _ (e 0) (e 1) (e 2)

theorem backStep (j : CubicSite) (d : C19Neighbor) : back (endSite j d) = nb j d := by
  unfold endSite lead back
  rw [commuteStep j 17 d]
  exact reverseSite _ 17

theorem weightBack (d : C19Neighbor) : c19Weight (c19Reverse d) = c19Weight d := by
  fin_cases d <;> rfl

theorem distinctStep {d : C19Neighbor} (hd : rise d = 1) : c19Reverse d ≠ 14 := by
  have h : ∀ t, rise t = 1 → c19Reverse t ≠ 14 := by decide
  exact h _ hd

/-- To gain three planes in two hops the unique double step must
occur exactly once. The other step is then fixed by the endpoint. -/
theorem paths (j : CubicSite) {d : C19Neighbor} (hd : rise d = 1)
    (u v : C19Neighbor) (hu : u ≠ c19Reverse d) (ht : u ≠ 14) :
    nb (nb (endSite j d) u) v ≠ j := by
  intro eq
  have b : ∀ t, t ≠ 14 → -2 < rise t := by decide
  have h := congrArg depth eq
  rw [stepDepth,stepDepth,endDepth j hd,← rise,← rise] at h
  have vv : v = 14 := by by_contra hn; have := b u ht; have := b v hn; omega
  subst v
  rw [commuteStep] at eq
  change nb (back (endSite j d)) u = j at eq
  rw [backStep] at eq
  exact hu (uniqueOffset _ _ _ (eq.trans (reverseSite j d).symm))

theorem flipFacts (d : C19Neighbor) :
    rise (flipDir d) = rise d ∧ skew (flipDir d) = -skew d ∧ c19Reverse (flipDir d) = flipDir (c19Reverse d) := by
  revert d; decide

theorem fixedMirror {j : CubicSite} {b : ℤ} (h : lateral j = b) : mirror b j = j := by
  unfold lateral at h
  funext k; fin_cases k <;> simp [mirror] <;> omega

theorem pairOrder (j : CubicSite) (b : ℤ) (hj : lateral j = b) (hb : 0 < b)
    {d : C19Neighbor} (hd : skew d = 1) :
    c19SliceKernel (nb j d) < c19SliceKernel (nb j (flipDir d)) := by
  have e : flipDir (flipDir d) = d := by clear hd; revert d; decide
  have lt : lateral (nb j (flipDir d)) < b := by
    rw [lateralStep,(flipFacts d).2.1,hd,hj]; omega
  simpa only [mirroredNeighbor,fixedMirror hj,e] using greenOrder hb _ lt

end LightDeflection.Dynamic
