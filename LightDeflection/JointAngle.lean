import LightDeflection.JointLight
noncomputable section
namespace LightDeflection.Joint
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Matter

/-- Same populated shot for both pairs of planes. The integer center
fixes reflection symmetry and is distinct from physical impact. -/
structure Shot where
  j : Run
  b : ℤ
  sym : Dynamic.reflected b j.A = j.A
  N : ℕ

structure Span (x : Shot) where
  lo : ℤ
  hi : ℤ
  ordered : lo < hi
  enter : 0 < Carrier.net x.j 0 x.N lo mass
  leave : 0 < Carrier.net x.j 0 x.N hi mass

variable (x : Shot)

def centerAt (t : ℤ) (s : ℝ) :=
  Carrier.net x.j s x.N t (offset x.b) / Carrier.net x.j s x.N t mass

def planeRate (ω : ℝ) (t : ℤ) :=
  deriv (fun s => plane (reach x.j.A (x.N+1)) t (offset x.b) (linkRecord ω (lit x.j s) x.N)) 0 /
    Carrier.net x.j 0 x.N t mass

theorem centerZero (t : ℤ) : centerAt x t 0 = 0 := by
  rw [centerAt,Carrier.centered x.j x.sym,zero_div]

theorem centerSlope (ω : ℝ) (t : ℤ) (h : 0 < Carrier.net x.j 0 x.N t mass) :
    HasDerivAt (centerAt x t) (planeRate x ω t) 0 := by
  have f := (Carrier.smoothNet x.j x.N t (offset x.b)).hasDerivAt
  have g := (Carrier.smoothNet x.j x.N t mass).hasDerivAt
  have m := f.div g h.ne'
  have a : (fun s => plane (reach x.j.A (x.N+1)) t (offset x.b) (linkRecord ω (lit x.j s) x.N)) =
      (fun s => Carrier.net x.j s x.N t (offset x.b)) := funext fun s => (planeEq ω _ _ _ _ _).symm
  rw [Carrier.centered x.j x.sym] at m
  rw [planeRate,a]
  convert m using 1
  all_goals first | rfl | (field_simp; ring)

def directionAt (u : Span x) (s : ℝ) :=
  Real.arctan ((centerAt x u.hi s - centerAt x u.lo s) / Flyby.separation u.lo u.hi)

def slopeAt (ω : ℝ) (u : Span x) :=
  (planeRate x ω u.hi - planeRate x ω u.lo) / Flyby.separation u.lo u.hi

theorem directionSlope (ω : ℝ) (u : Span x) :
    HasDerivAt (directionAt x u) (slopeAt x ω u) 0 := by
  have m := ((centerSlope x ω _ u.leave).sub (centerSlope x ω _ u.enter)).div_const
    (Flyby.separation u.lo u.hi)
  simpa [directionAt,slopeAt,Function.comp_def,centerZero] using!
    (Real.hasDerivAt_arctan _).comp 0 m

/-- Positive impact. offset is outward-positive, so subtract outgoing from incoming. -/
def inward (p q : Span x) (s : ℝ) :=
  (directionAt x p s - directionAt x q s) - (directionAt x p 0 - directionAt x q 0)

def lightRate (ω : ℝ) (p q : Span x) := slopeAt x ω p - slopeAt x ω q

theorem lightSlope (ω : ℝ) (p q : Span x) :
    HasDerivAt (inward x p q) (lightRate x ω p q) 0 :=
  ((directionSlope x ω p).sub (directionSlope x ω q)).sub_const _

theorem frequencyIndependent (ω ν : ℝ) (p q : Span x) :
    lightRate x ω p q = lightRate x ν p q :=
  (lightSlope x ω p q).unique (lightSlope x ν p q)

end LightDeflection.Joint
