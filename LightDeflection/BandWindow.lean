import LightDeflection.DetectorBand
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem mixMono (L : Window) {a b c d p q r s : ℝ}
    (ha : a ≤ p) (hb : b ≤ q) (hc : c ≤ r) (hd : d ≤ s) :
    mix L a b c d ≤ mix L p q r s := by
  unfold mix
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (Complex.normSq_nonneg _))
    (mul_le_mul_of_nonneg_left hb (Complex.normSq_nonneg _)))
    (mul_le_mul_of_nonneg_left hc (Complex.normSq_nonneg _)))
    (mul_le_mul_of_nonneg_left hd (Complex.normSq_nonneg _))

variable (L : Window) (j : CubicSite) (s : ℝ)
def bandMix (m : ℕ) :=
  mix L (band j s m) (band j s (m+1)) (band j s (m+2)) (band j s (m+3))

theorem mixLayer (n : ℕ) (t : ℤ) (w : Bond)
    (a b c d : CubicSite → CubicSite → ℝ) :
    layer j n t w (fun i l => mix L (a i l) (b i l) (c i l) (d i l)) =
      mix L (layer j n t w a) (layer j n t w b) (layer j n t w c) (layer j n t w d) := by
  simp only [layer,plane,mix,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  split <;> ring

theorem filteredBand (n : ℕ) {t : ℤ} (ht : t = 2 ∨ t = 4)
    {w : Bond} (hw : channelWeight j w) (m : ℕ) (hm : m ≤ n+1) :
    layer j n t (fun i d => |w i d|) (linkAt (L.read (launchField j s)) m) ≤ bandMix L j s m := by
  let f := launchField j s
  refine le_trans ?_ (mixMono L (bandCaps j s n ht hw m (by omega))
    (bandCaps j s n ht hw (m+1) (by omega)) (bandCaps j s n ht hw (m+2) (by omega))
    (bandCaps j s n ht hw (m+3) (by omega)))
  rw [← mixLayer,layer,layer,plane,plane]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro d _
  split
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (windowLink L f m i (nb i d))
        (by unfold c19Weight; split <;> norm_num)) (abs_nonneg _)
  · exact le_rfl

theorem fluxLayer (f : Field) (n : ℕ) (t : ℤ) (w : Bond) :
    |layer j n t w (fun i l => sample f i l n)| ≤
      layer j n t (fun i d => |w i d|) (linkAt f n) +
      layer j n t (fun i d => |w i d|) (linkAt f (n+1)) := by
  simp only [layer,plane,← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  split
  · have p : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
    rw [abs_mul,abs_mul,abs_of_nonneg p,← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fluxBound ..) p) (abs_nonneg _)
  · simp

def meter (t : ℤ) (w : Bond) (n : ℕ) := collected L j n t w s

theorem rawChange (n : ℕ) {t : ℤ} (ht : t = 2 ∨ t = 4)
    {w : Bond} (hw : channelWeight j w) :
    |meter raw j s t w (n+1) - meter raw j s t w n| ≤ band j s n + band j s (n+1) := by
  rw [meter,meter,layerChange,rawRead]
  exact (fluxLayer _ _ _ _ _).trans (add_le_add
    (bandCaps j s n ht hw n (by omega)) (bandCaps j s n ht hw (n+1) (by omega)))

theorem filteredChange (n : ℕ) {t : ℤ} (ht : t = 2 ∨ t = 4)
    {w : Bond} (hw : channelWeight j w) :
    |meter L j s t w (n+1) - meter L j s t w n| ≤ bandMix L j s n + bandMix L j s (n+1) := by
  rw [meter,meter,layerChange]
  exact (fluxLayer _ _ _ _ _).trans (add_le_add
    (filteredBand L j s n ht hw n (by omega)) (filteredBand L j s n ht hw (n+1) (by omega)))

end LightDeflection.Dynamic.Flyby.Modes
