import LightDeflection.ForceStart
import LightDeflection.WakeNorm
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem directBudget (p : Shot) (m N : ℕ) (hm : 0 < m) :
    kickMass p m N ≤ 32 * weight p m N 0 := by
  obtain ⟨a,b⟩ := drives
    (show Stage1.FreelyEvolves Wave.tick p.run from launched _ _ _ _ _)
    (priorEmpty p (Nat.zero_le m) hm) (priorEmpty p (by omega : 1 ≤ m) hm)
  have c := driveTotal reference_rotors.1 a N
  have d := driveTotal reference_rotors.2.1 b N
  let i := p.station m
  have v : weight p m N 0 =
      ∑ k ∈ Finset.range (N+1), (‖(p.run (k+1)).chi i 0‖^2 + ‖(p.run (k+1)).psi i 0‖^2) := by
    simp only [weight,powerAt,signalPower,Complex.normSq_eq_norm_sq]; rfl
  rw [v,Finset.sum_add_distrib]
  have t (k : ℕ) (_ : k ∈ Finset.range N) :
      kickSize p m k ^ 2 ≤ 2*(‖chiDrive (p.run (k+1)) i‖^2 + ‖psiDrive (p.run (k+1)) i‖^2) := by
    unfold kickSize i
    nlinarith only [sq_nonneg (‖chiDrive (p.run (k+1)) (p.station m)‖ -
      ‖psiDrive (p.run (k+1)) (p.station m)‖)]
  have u := Finset.sum_le_sum t
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at u
  have w : kickMass p m N ≤ ∑ k ∈ Finset.range N, kickSize p m k ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun _ _ _ => sq_nonneg _)
  unfold i at u ⊢
  linarith only [u,c,d,w]

theorem improvedMinimum (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {b c : ℝ} (hb : 0 < b) (h : ∀ᶠ n in atTop, c ≤ activeFraction n (m n) b)
    {η : ℝ} (small : η < c*b^2/32) :
    ∀ᶠ n in atTop, η ≤ afterAt 76 n (m n) := by
  have a := prefixGone 76 (by decide) m r
  have gap : 0 < c*b^2/32-η := sub_pos.mpr small
  filter_upwards [eventually_gt_atTop (0:ℕ),h,a.eventually (gt_mem_nhds gap)] with n hn u v
  have t := (countLower (testShot 76 n) (m n) (76*n) b hb).trans
    (directBudget _ _ _ (hn.trans_le (r n).1))
  have w := mul_le_mul_of_nonneg_left t (by unfold pitchStep PulseSpeed.mesh; positivity : 0 ≤ pitchStep n)
  change collectedAt 76 n (m n) - afterAt 76 n (m n) < c*b^2/32-η at v
  unfold collectedAt at v
  unfold activeFraction at u
  linarith only [v,w,mul_le_mul_of_nonneg_right u (sq_nonneg b)]

end LightDeflection.Receiver
