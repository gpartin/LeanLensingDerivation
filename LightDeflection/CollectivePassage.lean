import LightDeflection.CollectiveBound
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def running (f : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, f k

private theorem diffBound {x y a b : ℝ} (l : a ≤ x) (r : y ≤ b) : y-x ≤ b-a :=
  sub_le_sub r l

/-- The signed upper series may converge conditionally. A lower floor
prevents the nonnegative accumulated slack from diverging. -/
theorem squeezeRecord {f l u : ℕ → ℝ} {A B z : ℝ}
    (between : ∀ n, l n ≤ f n ∧ f n ≤ u n)
    (bounds : ∀ n, A ≤ running l n ∧ running u n ≤ B)
    (lim : Tendsto (running u) atTop (𝓝 z)) :
    (∀ n, A ≤ running f n ∧ running f n ≤ B) ∧
    ∃ t, Tendsto (running f) atTop (𝓝 t) ∧ t ≤ B := by
  have mid (n) : A ≤ running f n ∧ running f n ≤ B :=
    ⟨(bounds n).1.trans (Finset.sum_le_sum fun k _ => (between k).1),
      (Finset.sum_le_sum fun k _ => (between k).2).trans (bounds n).2⟩
  let slack := running (fun i => u i - f i)
  have eq (n) : slack n = running u n - running f n := Finset.sum_sub_distrib u f
  have mono : Monotone slack := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono h) (fun k _ _ => sub_nonneg.mpr (between k).2)
  have top : BddAbove (Set.range slack) := by
    refine ⟨B-A,?_⟩
    rintro _ ⟨n,rfl⟩
    rw [eq]
    exact diffBound (mid n).1 (bounds n).2
  have t : Tendsto (running f) atTop (𝓝 (z - ⨆ n, slack n)) := by
    apply (lim.sub (tendsto_atTop_ciSup mono top)).congr
    intro n
    rw [eq,sub_sub_cancel]
  exact ⟨mid,_,t,le_of_tendsto t (Eventually.of_forall fun n => (mid n).2)⟩

structure Choice where
  α : ℝ
  β : ℝ
  μ : ℝ

variable (q : History) (j : CubicSite) (p : ℕ → Choice)

def lower (n : ℕ) :=
  max (-Screen.overlapCost q j n)
    (center q j n (p n).α - cap q j n (p n).α (p n).β (p n).μ)

def upper (n : ℕ) :=
  min (Screen.overlapCost q j n)
    (center q j n (p n).α + cap q j n (p n).α (p n).β (p n).μ)

private theorem box {x y b c : ℝ} (a : |x| ≤ b) (d : |x-y| ≤ c) :
    max (-b) (y-c) ≤ x ∧ x ≤ min b (y+c) := by
  rw [abs_le] at a d
  exact ⟨max_le a.1 (by linarith),le_min a.2 (by linarith)⟩

theorem bothBounds (h : Stage1.FreelyEvolves Wave.tick q) (n : ℕ) :
    lower q j p n ≤ Screen.late q j n ∧ Screen.late q j n ≤ upper q j p n :=
  box (Screen.stepBound q j n) (centeredBound q j n (p n).α (p n).β (p n).μ h)

attribute [local irreducible] lower upper window earlyTurn Screen.late screen running

private theorem inward {x y b : ℝ} (h : y ≤ b) (k : b < -x) : x+y < 0 := by linarith

theorem lasting (h : Stage1.FreelyEvolves Wave.tick q) (A B z : ℝ)
    (bounds : ∀ n, A ≤ running (lower q j p) n ∧ running (upper q j p) n ≤ B)
    (gap : B < -earlyTurn q j)
    (lim : Tendsto (running (upper q j p)) atTop (𝓝 z)) :
    persistentSide q j := by
  obtain ⟨mid,t,k,hi⟩ := squeezeRecord (bothBounds q j p h) bounds lim
  constructor
  · refine ⟨earlyTurn q j + t,?_,inward hi gap⟩
    unfold passed
    apply (tendsto_add_atTop_iff_nat 2).mp
    unfold running at k
    exact (k.const_add (earlyTurn q j)).congr'
      (Eventually.of_forall fun n => (Screen.through q j n).symm)
  · intro n
    rw [Screen.through]
    have b := (mid n).2
    unfold running at b
    exact inward b gap

end LightDeflection.Dynamic.Links.Collective
