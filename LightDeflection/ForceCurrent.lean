import LightDeflection.PairPassage
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def sample (f : Field) (i l : CubicSite) (n : ℕ) :=
  Carrier.flux (f n i) (f (n+1) i) (f (n+2) i)
    (f n l) (f (n+1) l) (f (n+2) l)

def crossSample (e o : Field) (i l : CubicSite) (n : ℕ) :=
  sample (e+o) i l n - sample e i l n - sample o i l n

def swing (o : Field) (n : ℕ) (i : CubicSite) := o (n+1) i - o n i

def pairSpeed (e o : Field) (i l : CubicSite) (n : ℕ) :=
  dotR (e n l + e (n+1) l) (swing o n i) -
  dotR (e n i + e (n+1) i) (swing o n l)

def edgeTerm (e o : Field) (i l : CubicSite) (n : ℕ) :=
  dotR (e n l + e n i) (o n l - o n i)

set_option maxHeartbeats 1200000 in
theorem polarizedStep (e o : Field) (i l : CubicSite) (n : ℕ) :
    crossSample e o i l n =
      (pairSpeed e o i l n + pairSpeed e o i l (n+1) +
       edgeTerm e o i l (n+2) - edgeTerm e o i l n)/2 := by
  simp [crossSample,sample,Carrier.flux,pairSpeed,edgeTerm,swing,dotR,
    Complex.normSq_apply,Complex.mul_re]
  ring

def primitive (e : Field) (n : ℕ) (i : CubicSite) :=
  ∑ k ∈ Finset.range n, (e k i + e (k+1) i)

def pairedForce (e g : Field) (i l : CubicSite) (n : ℕ) :=
  dotR (primitive e (n+1) i) (g n l) - dotR (primitive e (n+1) l) (g n i)

def carryTerm (e o : Field) (i l : CubicSite) (n : ℕ) :=
  dotR (primitive e n l) (swing o n i) - dotR (primitive e n i) (swing o n l)

def endTerm (e o : Field) (i l : CubicSite) (n : ℕ) :=
  carryTerm e o i l n + (pairSpeed e o i l n +
    edgeTerm e o i l n + edgeTerm e o i l (n+1))/2

def follows (o g : Field) := ∀ n i, swing o (n+1) i - swing o n i = g n i

theorem speedByForce {o g : Field} (h : follows o g) (e : Field) (i l : CubicSite) (n : ℕ) :
    pairSpeed e o i l n = pairedForce e g i l n +
      (carryTerm e o i l (n+1) - carryTerm e o i l n) := by
  rw [pairedForce,← h n i,← h n l]
  have r (j) : primitive e (n+1) j = primitive e n j + (e n j + e (n+1) j) :=
    Finset.sum_range_succ _ _
  simp only [pairSpeed,carryTerm,r,dotR,Complex.mul_re,Complex.add_re,Complex.add_im,
    star_sub,Complex.sub_re,Complex.sub_im]
  ring

theorem forceAtLink {o g : Field} (h : follows o g) (e : Field) (i l : CubicSite) (N : ℕ) :
    ∑ n ∈ Finset.range N, crossSample e o i l n =
      (∑ n ∈ Finset.range N, pairedForce e g i l n) +
        (endTerm e o i l N - endTerm e o i l 0) := by
  have step (n : ℕ) : crossSample e o i l n = pairedForce e g i l n +
      (endTerm e o i l (n+1) - endTerm e o i l n) := by
    rw [polarizedStep,endTerm,endTerm]
    linarith only [speedByForce h e i l n]
  simp only [step,Finset.sum_add_distrib,Finset.sum_range_sub]

end LightDeflection.Dynamic.Flyby.Modes
