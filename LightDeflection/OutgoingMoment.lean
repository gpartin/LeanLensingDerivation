import LightDeflection.GlobalMoment
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def fromPlane (t : ℤ) : Coordinate := fun i => (depth i : ℝ) - t

theorem measureDepth (t : ℤ) : measures (fromPlane t) alongAxis := by
  intro i d
  simp only [fromPlane,alongAxis,stepDepth,rise,Int.cast_add]
  ring

variable (j : CubicSite) (s : ℝ) (t : ℤ) (r : Coordinate) (a : Axis)

def frontMoment (n : ℕ) :=
  ∑ i ∈ downstream (cloud j n) t, r i * Carrier.energy (lit (setup j) s) n i

def rearMoment (n : ℕ) :=
  ∑ i ∈ (cloud j n).filter (fun i => depth i < t), r i * Carrier.energy (lit (setup j) s) n i

theorem splitCloud (n : ℕ) : firstMoment j s r n =
    frontMoment j s t r n + rearMoment j s t r n := by
  simp only [frontMoment,rearMoment,downstream,firstMoment,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : t ≤ depth i
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem forwardFloor (n : ℕ) :
    firstMoment j s (fromPlane t) n ≤ frontMoment j s t (fromPlane t) n := by
  rw [splitCloud j s t]
  apply add_le_of_nonpos_right
  apply Finset.sum_nonpos
  intro i hi
  have h : depth i < t := (Finset.mem_filter.mp hi).2
  apply mul_nonpos_of_nonpos_of_nonneg _ (Carrier.positive _ _ _)
  exact sub_nonpos.mpr (by exact_mod_cast h.le)

def integratedWork (n : ℕ) := ∑ k ∈ Finset.range n, workMoment j s r k

def transportSum (n : ℕ) :=
  ∑ k ∈ Finset.range n, (momentum j s a k + momentum j s a (k+1))

theorem fullMotion (h : measures r a) (n : ℕ) :
    firstMoment j s r n = firstMoment j s r 0 + integratedWork j s r n + transportSum j s a n := by
  have e := Finset.sum_congr (s₁:=Finset.range n) rfl (fun k _ => centroidStep j s r a h k)
  rw [Finset.sum_range_sub,Finset.sum_add_distrib] at e
  unfold integratedWork transportSum
  linarith only [e]

/-- Signed work and energy on the launch side have independent effects. -/
def correction (n : ℕ) :=
  firstMoment j s r 0 + integratedWork j s r n - rearMoment j s t r n

theorem frontLaw (h : measures r a) (n : ℕ) :
    frontMoment j s t r n = transportSum j s a n + correction j s t r n := by
  have e := fullMotion j s r a h n
  rw [splitCloud j s t r n] at e
  unfold correction
  linarith only [e]

/-- Each impulse changes both successive half currents from then on. -/
theorem weightedTransfer (n : ℕ) :
    transportSum j s a n = 2 * (n:ℝ) * momentum j s a 0 +
      ∑ k ∈ Finset.range n, (2 * ((n:ℝ) - k) - 1) * transfer j s a k := by
  induction n with
  | zero => simp [transportSum]
  | succ n ih =>
    rw [transportSum,Finset.sum_range_succ,← transportSum,ih,Finset.sum_range_succ]
    have e := transferLaw j s a n
    have u := globalImpulse j s a n
    push_cast
    have shift : (∑ k ∈ Finset.range n, (2 * ((n:ℝ)+1-k) - 1) * transfer j s a k) =
        (∑ k ∈ Finset.range n, (2 * ((n:ℝ)-k) - 1) * transfer j s a k) +
        2 * ∑ k ∈ Finset.range n, transfer j s a k := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [shift]
    linarith only [e,u]

end LightDeflection.Dynamic.Flyby.Modes
