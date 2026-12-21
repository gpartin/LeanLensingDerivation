import LightDeflection.JointAngle
noncomputable section
namespace LightDeflection.Joint
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Matter

/-- A dark site cannot turn on by rotation alone, even with a different
real rotation rate at every step. -/
theorem staysDark (x : ℕ → ℂ) (z : x 0 = 0) (o : x 1 = 0) (N : ℕ)
    (m : ∀ n < N, ∃ ω : ℝ, mismatch ω (x n) (x (n+1)) (x (n+2)) = 0) :
    ∀ n ≤ N, x n = 0 ∧ x (n+1) = 0 := by
  intro n hn
  induction n with
  | zero => exact ⟨z,o⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨w,h⟩ := m n hn
    exact ⟨b,by simpa [mismatch,a,b] using h⟩

/-- Applies to the populated packet, without a frequency assumption. -/
theorem needsCorrection (j : Run) (s : ℝ) (N : ℕ) (t : ℤ)
    (away : ∀ i d, t ≤ depth i → depth (nb i d) < t → i ∉ j.A ∧ nb i d ∉ j.A)
    (positive : 0 < Carrier.net j s N t mass) :
    ∃ i : CubicSite, i ∉ j.A ∧ (∃ d, (t ≤ depth i ∧ depth (nb i d) < t) ∨
      (depth i < t ∧ t ≤ depth (nb i d))) ∧
      ∃ n < N, ∀ ω : ℝ, mismatch ω (Carrier.amp (lit j s) n i)
        (Carrier.amp (lit j s) (n+1) i) (Carrier.amp (lit j s) (n+2) i) ≠ 0 := by
  by_contra! h
  have eq : Carrier.net j s N t mass = 0 := by
    unfold Carrier.net plane
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro d _
    split
    · rename_i cut
      obtain ⟨u,v⟩ := away i d cut.1 cut.2
      have l (p : CubicSite) (hp : p ∉ j.A) (edge : ∃ k,
          (t ≤ depth p ∧ depth (nb p k) < t) ∨ (depth p < t ∧ t ≤ depth (nb p k))) :=
        staysDark (fun n => Carrier.amp (lit j s) n p)
          (Carrier.silent j s (N:=0) hp 0 le_rfl).1 (Carrier.silent j s (N:=0) hp 0 le_rfl).2
          N (h p hp edge)
      have f := l i u ⟨d,.inl cut⟩
      have g := l (nb i d) v ⟨c19Reverse d,.inr ⟨cut.2,by rw [reverseSite]; exact cut.1⟩⟩
      apply mul_eq_zero_of_right
      unfold Carrier.across
      apply Finset.sum_eq_zero
      intro n hn
      have k := Finset.mem_range.mp hn
      simp [Carrier.flow,Carrier.flux,(f n k.le).1,(f n k.le).2,(f (n+1) k).2,
        (g n k.le).1,(g n k.le).2,(g (n+1) k).2,dotR]
    · rfl
  exact positive.ne' eq

end LightDeflection.Joint
