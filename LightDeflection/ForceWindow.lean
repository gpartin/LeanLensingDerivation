import LightDeflection.TailForces
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ)

def laterWave (u : ℝ) := twiceSummed (fun k i =>
  if u ≤ 2*((k:ℝ)+2) then oddPart (lateral j) (increment j s) k i else 0)

theorem earlySilent {k : ℕ} {i : CubicSite} (h : i ∉ reach (tandem j) (k+1)) :
    increment j s k i = 0 := by
  have a := Carrier.silent (setup j) s (N:=k+1) h k (by omega)
  have b := Carrier.silent (setup j) s (N:=k+1) h (k+1) le_rfl
  have z := nativeStep j s i k
  simp only [launchField,a.1,a.2,b.2,mul_zero,sub_zero,zero_add] at z
  exact z.symm

theorem windowLocal (u : ℝ) {i : CubicSite}
    (hi : u ≤ ahead j i + |inwardAxis j i|) :
    (∀ m, forceWave j s m i = laterWave j s u m i) ∧
    (∀ d m, forceWave j s m (nb i d) = laterWave j s u m (nb i d)) := by
  have off (x : CubicSite) (hx : u ≤ ahead j x + |inwardAxis j x|)
      (k : ℕ) (hk : 2*((k:ℝ)+2) < u) : x ∉ reach (tandem j) (k+1+1) := by
    intro hy
    have a := narrow j hy
    have b : |(lateral x:ℝ) - lateral j| + depth x ≤ (depth j:ℝ) + 2*(k+1+1:ℝ) := by
      exact_mod_cast a
    rw [ahead,inwardAxis,abs_neg,arm] at hx
    linarith
  have hm : u ≤ ahead j (mirror (lateral j) i) + |inwardAxis j (mirror (lateral j) i)| := by
    simpa only [ahead,sameDepth,inwardAxis,mirrorArm,abs_neg] using hi
  have loc (x : CubicSite)
      (hx : ∀ k : ℕ, 2*((k:ℝ)+2) < u → x ∉ reach (tandem j) (k+1) ∧
        mirror (lateral j) x ∉ reach (tandem j) (k+1)) (m : ℕ) :
      forceWave j s m x = laterWave j s u m x := by
    unfold forceWave laterWave twiceSummed
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    split
    · rfl
    · next h =>
        obtain ⟨p,t⟩ := hx k (lt_of_not_ge h)
        simp [oddPart,earlySilent j s p,earlySilent j s t]
  constructor
  · exact loc i (fun k h => ⟨smaller (off i hi k h), smaller (off _ hm k h)⟩)
  · intro d
    apply loc
    intro k h
    rw [mirroredNeighbor]
    exact ⟨around (off i hi k h) d, around (off _ hm k h) _⟩

theorem windowCost (u : ℝ) {i : CubicSite} (hi : u ≤ ahead j i + |inwardAxis j i|) (n : ℕ) :
    waveCost (forceWave j s) n i = waveCost (laterWave j s u) n i ∧
    overlapCost (commonWave j s) (forceWave j s) n i =
      overlapCost (commonWave j s) (laterWave j s u) n i := by
  obtain ⟨h,k⟩ := windowLocal j s u hi
  simp only [waveCost,overlapCost,h,k,and_self]

end LightDeflection.Dynamic.Flyby.Modes
