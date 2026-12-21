import LightDeflection.StationFloor
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def survives (D : ℕ) (m : ℕ → ℕ) (ε : ℝ) :=
  ∀ᶠ n in atTop, ε / 2 ≤ afterAt D n (m n)

theorem lateFloor (D : ℕ) (m : ℕ → ℕ) (hd : 2 ≤ D) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {ε : ℝ} (he : 0 < ε) (h : ∀ᶠ n in atTop, ε ≤ collectedAt D n (m n)) :
    survives D m ε := by
  have small := (prefixGone D hd m r).eventually (gt_mem_nhds (half_pos he))
  filter_upwards [small,h] with n s f
  change collectedAt D n (m n) - afterAt D n (m n) < ε / 2 at s
  linarith only [s,f]

def passes (D n : ℕ) (z : ℤ) :=
  0 < netCut n (D*n) z ∧ 0 < ∑ k ∈ Finset.range (D*n), direct n k z

theorem fromScore (D n m : ℕ) (p t : ℝ) (ht : 0 ≤ t) (hp : 0 < p)
    (hc : p ≤ netCut n (D*n) (2*m)) (h : 0 < floorAt D n m p t) :
    passes D n (2*m) := by
  have a : 0 ≤ pitchStep n := by unfold pitchStep PulseSpeed.mesh; positivity
  exact ⟨hp.trans_le hc,witnessPositive ht (pos_of_mul_pos_right h a) hc⟩

def margins (D n : ℕ) (ε : ℝ) :=
  0 < guaranteed D n (D*n) ∧
  (∃ u ≥ 0, ε ≤ nearFloor D n u) ∧ (∃ v ≥ 0, ε ≤ farFloor D n v)

theorem passageTest (D : ℕ) (hd : 2 ≤ D) {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ n in atTop, margins D n ε) :
    survives D (fun n => n) ε ∧ survives D (fun n => 2*n) ε ∧
    ∀ᶠ n in atTop, passes D n (2*n) ∧ passes D n (4*n) := by
  have w : ∀ᶠ n in atTop, (ε ≤ collectedAt D n n ∧ ε ≤ collectedAt D n (2*n)) ∧
      passes D n (2*n) ∧ passes D n (4*n) := by
    filter_upwards [h,eventually_ge_atTop 2] with n f hn
    obtain ⟨pos,⟨u,hu,a⟩,⟨v,hv,b⟩⟩ := f
    have l := bothFloors D n hn u v hu hv
    have m : 0 ≤ held D n (D*n) := Finset.sum_nonneg fun _ _ => Carrier.positive _ _ _
    have e : 0 ≤ debit D n (D*n) := le_min
      ((abs_nonneg _).trans (cancelled D n (D*n))) (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    have p : 0 < netCut n (D*n) (2*n) := by
      unfold guaranteed at pos
      linarith only [pos,m,e]
    refine ⟨⟨a.trans l.1,b.trans l.2⟩,fromScore D n n _ u hu p le_rfl (he.trans_le a),?_⟩
    rw [show 4*(n:ℤ) = 2*((2*n:ℕ):ℤ) by omega]
    apply fromScore D n (2*n) _ v hv pos _ (he.trans_le b)
    rw [show 2*((2*n:ℕ):ℤ) = 4*(n:ℤ) by omega]
    exact lowerExit D n _ hn le_rfl
  exact ⟨lateFloor D _ hd (by intro n; omega) he (w.mono fun _ a => a.1.1),
    lateFloor D _ hd (by intro n; omega) he (w.mono fun _ a => a.1.2),
    w.mono fun _ a => a.2⟩

end LightDeflection.Receiver
