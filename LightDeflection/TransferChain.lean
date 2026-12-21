import LightDeflection.FlightScale
/-! Propagate transmission from one finite-window certificate, using
time control on differences of successive downstream planes. -/
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (r : Run) (b t : ℤ)

def cut (t : ℤ) (k : ℕ) := t + (k:ℤ)

def lossAt (k : ℕ) (s : ℝ) (N : ℕ) :=
  ∑ i ∈ strip (reach r.A (N+1)) (cut t k) (cut t (k+1)), retained r s N i

def crossAt (k : ℕ) (s : ℝ) (N : ℕ) :=
  betweenWork r b (cut t k) (cut t (k+1)) N s

theorem nextCut (k : ℕ) : cut t k < cut t (k+1) := by unfold cut; omega

theorem massStep (k : ℕ) :
    scan r (cut t (k+1)) mass = fun s N =>
      scan r (cut t k) mass s N - lossAt r t k s N := by
  funext s N
  rw [lossAt,← transmission r (nextCut t k).le,sub_sub_cancel]

theorem momentStepAt (k : ℕ) :
    scan r (cut t (k+1)) (offset b) = fun s N =>
      scan r (cut t k) (offset b) s N + crossAt r b t k s N := by
  funext s N
  rw [crossAt,betweenWork,← displacement r (nextCut t k).le]
  ring

def controlled (x : ℝ → ℕ → ℝ) := ∃ B, Tail x B

private theorem controlPair {x y : ℝ → ℕ → ℝ} (hx : controlled x) (hy : controlled y) :
    controlled (fun s n => x s n - y s n) ∧ controlled (fun s n => x s n + y s n) := by
  obtain ⟨B,h⟩ := hx
  obtain ⟨C,g⟩ := hy
  have k := h.total.add g.total
  constructor
  all_goals
    refine ⟨_,k,?_⟩
    filter_upwards [h.bound,g.bound] with s hs gs
    intro n
  · have eq (a) : sample (fun t m => x t m - y t m) a n = sample x a n - sample y a n := by
      unfold sample; ring
    rw [eq,eq,show sample x s n - sample y s n - (sample x 0 n - sample y 0 n) =
      sample x s n - sample x 0 n - (sample y s n - sample y 0 n) by ring,mul_sub]
    exact ⟨(norm_sub_le _ _).trans (add_le_add (hs n).1 (gs n).1),
      (norm_sub_le _ _).trans (add_le_add (hs n).2 (gs n).2)⟩
  · have eq (a) : sample (fun t m => x t m + y t m) a n = sample x a n + sample y a n := by
      unfold sample; ring
    rw [eq,eq,show sample x s n + sample y s n - (sample x 0 n + sample y 0 n) =
      sample x s n - sample x 0 n + (sample y s n - sample y 0 n) by ring,mul_add]
    exact ⟨(norm_add_le _ _).trans (add_le_add (hs n).1 (gs n).1),
      (norm_add_le _ _).trans (add_le_add (hs n).2 (gs n).2)⟩

theorem prefixGap {u : ℤ} {B : ℕ → ℝ} (h : Tail (scan r u mass) B) (N : ℕ) :
    |light r u - scan r u mass 0 N| ≤ ∑' n, B (n+N) := by
  let U := scan r u mass
  have small (n) : ‖sample U 0 n‖ ≤ B n := (h.bound.self_of_nhds n).1
  have sm := h.total.of_norm_bounded small
  have p : ∑ n ∈ Finset.range N, sample U 0 n = U 0 N := by
    unfold sample
    rw [Finset.sum_range_sub,show U 0 0 = 0 from scanStart _ _ _ _,sub_zero]
  have tail := (summable_nat_add_iff N).mpr h.total
  have sn := tail.of_norm_bounded (fun n => small (n+N))
  change |(∑' n, sample U 0 n) - U 0 N| ≤ _
  rw [← sm.sum_add_tsum_nat_add N,p,add_sub_cancel_left,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm sn.norm).trans (sn.norm.tsum_le_tsum (fun n => small (n+N)) tail)

structure Chain (r : Run) (b t : ℤ) where
  horizon : ℕ
  B : ℕ → ℝ
  inlet : Tail (scan r t mass) B
  lateralIn : controlled (scan r t (offset b))
  lossControl : ∀ k, controlled (lossAt r t k)
  crossControl : ∀ k, controlled (crossAt r b t k)
  cap : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ cap k
  finite : Summable cap
  lossBound : ∀ k, ∀ᶠ N in atTop, lossAt r t k 0 N ≤ cap k
  margin : (∑' k, cap k) + (∑' n, B (n+horizon)) < scan r t mass 0 horizon

namespace Chain
variable {r b t} (h : Chain r b t)
include h

theorem tails (k : ℕ) :
    controlled (scan r (cut t k) mass) ∧ controlled (scan r (cut t k) (offset b)) := by
  induction k with
  | zero => simpa [cut] using And.intro (show controlled (scan r t mass) from ⟨_,h.inlet⟩) h.lateralIn
  | succ k ih =>
    rw [massStep,momentStepAt]
    exact ⟨(controlPair ih.1 (h.lossControl k)).1,(controlPair ih.2 (h.crossControl k)).2⟩

theorem throughput (k : ℕ) :
    Tendsto (scan r (cut t k) mass 0) atTop (𝓝 (light r (cut t k))) := by
  obtain ⟨_,c⟩ := (h.tails k).1
  exact (collect c (scanStart _ _ _) (smoothScan _ _ _)).1.self_of_nhds

theorem lossLaw (k : ℕ) :
    Tendsto (fun N => lossAt r t k 0 N) atTop
      (𝓝 (light r (cut t k) - light r (cut t (k+1)))) := by
  apply ((h.throughput k).sub (h.throughput (k+1))).congr'
  filter_upwards with N
  exact transmission r (nextCut t k).le 0 N

theorem positive (k : ℕ) :
    0 < light r t - (∑' n, h.cap n) ∧ light r t - (∑' n, h.cap n) ≤ light r (cut t k) := by
  have lo := (abs_le.mp (prefixGap r h.inlet h.horizon)).1
  constructor
  · linarith only [h.margin,lo]
  · have m : ∑ n ∈ Finset.range k, (light r (cut t (n+1)) - light r (cut t n)) ≥
        ∑ n ∈ Finset.range k, -h.cap n := by
      apply Finset.sum_le_sum
      intro n _
      linarith only [le_of_tendsto (h.lossLaw n) (h.lossBound n)]
    rw [Finset.sum_range_sub (fun n => light r (cut t n)),Finset.sum_neg_distrib,
      show cut t 0 = t by simp [cut]] at m
    linarith only [m,h.finite.sum_le_tsum (Finset.range k) (fun i _ => h.nonneg i)]

theorem passage (k : ℕ) : Passage r b (cut t k) :=
  ⟨(h.tails k).1,(h.tails k).2,(h.positive k).1.trans_le (h.positive k).2⟩

end Chain

end LightDeflection.Dynamic.Flyby
