import LightDeflection.DriveHistory
noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Positive when the direct part accumulates inward. -/
def accumulated (g : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (g i + g (i+1))

theorem weightedSum (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (2*(i:ℝ)+1) * (g i - g (i+1))) =
      accumulated g n - 2*n*g n := by
  unfold accumulated
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    push_cast
    ring

private theorem recordLow (g : ℕ → ℝ) {u v : ℕ} (hu : u ≤ v)
    (low : ∀ i ∈ Finset.Icc u v, g v ≤ g i) :
    accumulated g u + 2*v*g v ≤ accumulated g v + 2*u*g v := by
  have step (n : ℕ) (a : u ≤ n) (b : n ≤ v) :
      accumulated g u + 2*n*g v ≤ accumulated g n + 2*u*g v := by
    induction n, a using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have l := low n (Finset.mem_Icc.mpr ⟨hn,by omega⟩)
      have r := low (n+1) (Finset.mem_Icc.mpr ⟨by omega,b⟩)
      rw [show accumulated g (n+1) = accumulated g n + (g n + g (n+1)) by
        rw [accumulated,Finset.sum_range_succ]; rfl]
      push_cast
      linarith only [l,r,ih (by omega)]
  exact step v hu le_rfl

/-- A one-sided weighted bound is enough even if the force changes sign.
Choose the smallest remaining magnitude between the two cutoffs. -/
theorem capDirect (g : ℕ → ℝ) (L : ℝ) (fade : Tendsto g atTop (𝓝 0))
    (cap : ∀ n, (∑ i ∈ Finset.range n, (2*(i:ℝ)+1)*(g i - g (i+1))) ≤ L)
    (u : ℕ) : accumulated g u ≤ L := by
  have lim := (fade.const_mul (2*(u:ℝ))).const_add L
  rw [mul_zero,add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop u] with m hm
  obtain ⟨v,hv,h⟩ := Finset.exists_min_image (Finset.Icc u m) g
    ⟨u,Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩
  have a := (Finset.mem_Icc.mp hv).1
  have b := (Finset.mem_Icc.mp hv).2
  have z := recordLow g a (fun i hi => h i (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans b⟩))
  have c := cap v
  rw [weightedSum] at c
  have d := mul_le_mul_of_nonneg_left (h m (Finset.mem_Icc.mpr ⟨hm,le_rfl⟩))
    (show (0:ℝ) ≤ 2*u by positivity)
  linarith only [z,c,d]

theorem settled (g : ℕ → ℝ) (L : ℝ) (fade : Tendsto g atTop (𝓝 0))
    (pos : ∀ n, 0 ≤ g n)
    (cap : ∀ n, (∑ i ∈ Finset.range n, (2*(i:ℝ)+1)*(g i - g (i+1))) ≤ L) :
    ∃ a, Tendsto (accumulated g) atTop (𝓝 a) ∧ 0 ≤ a := by
  have mono : Monotone (accumulated g) := by
    intro n m h
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (fun i _ _ => add_nonneg (pos i) (pos _))
  have up : BddAbove (Set.range (accumulated g)) := by
    refine ⟨L,?_⟩
    rintro _ ⟨n,rfl⟩
    exact capDirect g L fade cap n
  have endAt := tendsto_atTop_ciSup mono up
  exact ⟨_,endAt,ge_of_tendsto endAt (Eventually.of_forall fun n =>
    Finset.sum_nonneg fun i _ => add_nonneg (pos i) (pos _))⟩

end LightDeflection.Dynamic.Links
