import LightDeflection.CrestStorage
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (n : ℕ)

def trailMoment (l : ℤ) (r : Coordinate) :=
  ∑ i ∈ strip (cloud j n) l (tipCut j n), r i * Carrier.energy (lit (setup j) s) n i

theorem momentSplit {l : ℤ} (lo : l ≤ tipCut j n) (r : Coordinate) :
    frontMoment j s l r n =
      trailMoment j s n l r + frontMoment j s (tipCut j n) r n := by
  simp only [frontMoment,trailMoment,strip,downstream,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : tipCut j n ≤ depth i
  · simp [h,lo.trans h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem energySplit {l : ℤ} (lo : l ≤ tipCut j n) :
    frontEnergy j s l n =
      stripEnergy j s n l (tipCut j n) + frontEnergy j s (tipCut j n) n := by
  have a := momentSplit j s n lo (fun _ => 1)
  simp only [frontMoment,trailMoment,one_mul] at a
  exact a

theorem tipBound (hn : 0 < n) :
    frontEnergy j s (tipCut j n) n ≤ 177 * stripEnergy j s n (tipCut j n - 2) (tipCut j n) := by
  rw [tipDecomposition j s n hn]
  linarith only [gateBound j s n (l:=tipCut j n - 2) (t:=tipCut j n) (by omega),costBehind j s n hn]

theorem trailShare {l : ℤ} (hn : 0 < n) (lag : l + 2 ≤ tipCut j n) :
    frontEnergy j s l n ≤ 178 * stripEnergy j s n l (tipCut j n) := by
  have sub : strip (cloud j n) (tipCut j n-2) (tipCut j n) ⊆
      strip (cloud j n) l (tipCut j n) := by
    intro i hi
    obtain ⟨u,v,w⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨u,by omega,w⟩
  have a : stripEnergy j s n (tipCut j n - 2) (tipCut j n) ≤
      stripEnergy j s n l (tipCut j n) :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Carrier.positive ..)
  rw [energySplit j s n (show l ≤ tipCut j n by omega)]
  linarith only [tipBound j s n hn,a]

theorem halfEnergy {l : ℤ} (bath : Bath (Stage2.history s)) (hn : 0 < n)
    (lag : l + 2 ≤ tipCut j n) :
    frontEnergy j s l n ≤ 2 * stripEnergy j s n l (tipCut j n) + 176 * (1/400:ℝ)^n := by
  rw [energySplit j s n (show l ≤ tipCut j n by omega),tipDecomposition j s n hn]
  linarith only [gateBound j s n lag,crestSqBound j s n bath]

theorem floorMoment {l : ℤ} (near : depth j < l) (lag : l+2 ≤ tipCut j n) :
    (2*(n:ℝ)-2) * stripEnergy j s n (tipCut j n-2) (tipCut j n) ≤
      trailMoment j s n l (ahead j) := by
  let A := strip (cloud j n) (tipCut j n-2) (tipCut j n)
  have sub : A ⊆ strip (cloud j n) l (tipCut j n) := by
    intro i hi
    obtain ⟨u,v,w⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨u,by omega,w⟩
  have e : (∑ i ∈ A, ahead j i * Carrier.energy (lit (setup j) s) n i) ≤
      trailMoment j s n l (ahead j) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg sub
    intro i hi _
    have g := near.trans_le (Finset.mem_filter.mp hi).2.1
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast g.le)) (Carrier.positive ..)
  apply le_trans _ e
  rw [stripEnergy,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have u := (Finset.mem_filter.mp hi).2.1
  unfold tipCut at u
  apply mul_le_mul_of_nonneg_right _ (Carrier.positive ..)
  unfold ahead
  exact_mod_cast (show 2*(n:ℤ)-2 ≤ depth i - depth j by omega)

theorem comparable {l : ℤ} (near : depth j < l) (lag : l+2 ≤ tipCut j n) :
    frontMoment j s l (ahead j) n ≤ 532 * trailMoment j s n l (ahead j) := by
  have hn : 2 ≤ n := by unfold tipCut at lag; omega
  have f : 2*((n:ℝ)+1)*177 ≤ 531*(2*(n:ℝ)-2) := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have p : 0 ≤ stripEnergy j s n (tipCut j n-2) (tipCut j n) :=
    Finset.sum_nonneg (fun _ _ => Carrier.positive ..)
  have a := (capFront j s (tipCut j n) n).trans
    (mul_le_mul_of_nonneg_left (tipBound j s n (by omega)) (by positivity))
  rw [momentSplit j s n (show l ≤ tipCut j n by omega)]
  linarith only [a,mul_le_mul_of_nonneg_right f p,floorMoment j s n near lag]

theorem trailLive {l : ℤ} (bath : Bath (Stage2.history s)) (near : depth j < l)
    (lag : l+2 ≤ tipCut j n) :
    0 < trailMoment j s n l (ahead j) ∧ 0 < stripEnergy j s n l (tipCut j n) := by
  have hn : 0 < n := by unfold tipCut at lag; omega
  obtain ⟨u,v⟩ := strictlyForward j bath hn near (show l ≤ tipCut j n by omega)
  constructor
  · linarith only [v,comparable j s n near lag]
  · linarith only [u,trailShare j s n hn lag]

end LightDeflection.Dynamic.Flyby.Modes
