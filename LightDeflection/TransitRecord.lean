import LightDeflection.RangeShot
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

/-- Transverse intensity in the two native fields. This is not a
conserved energy flux. -/
def signalPower (c p : C3) := Complex.normSq (c 0) + Complex.normSq (p 0)
def powerAt (p : Shot) (m : ℕ) (s : ℝ) (k : ℕ) :=
  let q := packet p.a p.e p.F (depth p.j) s (k+1)
  signalPower (q.chi (p.station m)) (q.psi (p.station m))

theorem powerBounds (p : Shot) (m k : ℕ) :
    p.read m k ^ 2 / 2 ≤ powerAt p m 0 k ∧ powerAt p m 0 k ≤ p.read m k ^ 2 := by
  let q := p.run (k+1)
  let i := p.station m
  change (‖q.chi i 0‖ + ‖q.psi i 0‖)^2/2 ≤ signalPower (q.chi i) (q.psi i) ∧
    signalPower (q.chi i) (q.psi i) ≤ (‖q.chi i 0‖ + ‖q.psi i 0‖)^2
  simp only [signalPower,Complex.normSq_eq_norm_sq]
  constructor <;> nlinarith only [sq_nonneg (‖q.chi i 0‖-‖q.psi i 0‖),
    mul_nonneg (norm_nonneg (q.chi i 0)) (norm_nonneg (q.psi i 0))]

theorem powerPositive (p : Shot) (m k : ℕ) (s : ℝ) : 0 ≤ powerAt p m s k :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem powerSmooth (p : Shot) (m k : ℕ) :
    DifferentiableAt ℝ (fun s => powerAt p m s k) 0 := by
  have h := packetSmooth p.a p.e p.F (depth p.j) (k+1)
  have a := h.1 (p.station m) 0
  have b := h.2 (p.station m) 0
  simp only [powerAt,signalPower,Complex.normSq_apply]
  fun_prop

/-- Raw sum in native acquisition steps, independent of arrival. -/
def weight (p : Shot) (m N : ℕ) (s : ℝ) :=
  ∑ k ∈ Finset.range (N+1), powerAt p m s k

theorem passageFinite (p : Shot) {m N : ℕ} (hm : 0 < m) (inside : m ≤ N) :
    0 < powerAt p m 0 m ∧ powerAt p m 0 m ≤ weight p m N 0 := by
  have pos : 0 < p.read m m := lt_of_lt_of_le
    (mul_pos (pow_pos (by norm_num : (0:ℝ)<1/3000) m) p.positive) (p.firstBand hm).1
  refine ⟨lt_of_lt_of_le (by positivity) (powerBounds p m m).1,?_⟩
  exact Finset.single_le_sum (f:=fun k => powerAt p m 0 k)
    (fun k _ => powerPositive p m k 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le inside))

def stamp (p : Shot) (m N : ℕ) (s : ℝ) :=
  (∑ k ∈ Finset.range (N+1), powerAt p m s k * durationAt p (p.station m) s k) /
    weight p m N s

theorem stampSmooth (p : Shot) {m N : ℕ} (hm : 0 < m) (inside : m ≤ N)
    (live : ∀ k < N, density ((p.run (k+1)).chi (p.station m)) ≠ 0) :
    DifferentiableAt ℝ (fun s => stamp p m N s) 0 := by
  obtain ⟨u,v⟩ := passageFinite p hm inside
  unfold stamp
  apply DifferentiableAt.div _ _ (u.trans_le v).ne'
  · apply DifferentiableAt.fun_sum
    intro k hk
    have := Finset.mem_range.mp hk
    exact (powerSmooth p m k).mul (clockRegular p (p.station m) k (by
      intro l hl
      exact live l (by omega)))
  · unfold weight
    exact DifferentiableAt.fun_sum fun k _ => powerSmooth p m k

end LightDeflection.Receiver
