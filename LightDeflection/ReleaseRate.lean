import LightDeflection.SignedRemainder
import LightDeflection.BandSign
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (N : ℕ)

def releaseRecord (m : ℕ) := ∑ k ∈ Finset.range m, (2*(k:ℝ)+1)*release j s (N+k)
def used (m : ℕ) := ∑ k ∈ Finset.range m, exposure j s (N+k)

theorem serialBand :
    Serial.Law (fun k => band j s (N+k)) (used j s N) (releaseRecord j s N) := by
  refine ⟨?_,exposed j s N⟩
  intro n
  rw [used,Finset.sum_range_succ,used,exposure,Nat.add_assoc,add_assoc]

/-- Clearing along arbitrarily late samples. There may still be
returns in between the samples. -/
def quietAgain (f : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∀ n, ∃ m, n ≤ m ∧ f m ≤ ε

theorem clearFromReturns {C : ℝ} (quiet : quietAgain (band j s))
    (cap : releaseBound j s N C) :
    (∀ m, used j s N m ≤ C) ∧ Tendsto (band j s) atTop (𝓝 0) := by
  have bd (u : ℕ) : used j s N u ≤ C := by
    by_contra! bad
    let ε := (used j s N u - C)/(2*(u:ℝ)+1)
    have pos : 0 < ε := div_pos (sub_pos.mpr bad) (by positivity)
    obtain ⟨m,le,g⟩ := quiet ε pos (N+u)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ m by omega)
    have a := Serial.upper (serialBand j s N) (show u ≤ k by omega)
      (b:=C) (fun i _ => cap i)
    have r := mul_le_mul_of_nonneg_left g (show (0:ℝ) ≤ 2*u by positivity)
    have e : ε * (2*(u:ℝ)+1) = used j s N u - C :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [a,r,e,pos]
  have sm : Summable (fun k => band j s (N+k)) := by
    apply summable_of_sum_range_le (fun k => bandNonneg j s (N+k)) (c:=C)
    intro m
    apply le_trans _ (bd m)
    exact Finset.sum_le_sum fun k _ => le_add_of_nonneg_right (bandNonneg _ _ _)
  refine ⟨bd,(tendsto_add_atTop_iff_nat N).mp ?_⟩
  simpa only [Nat.add_comm N] using sm.tendsto_atTop_zero

theorem releaseRate {a : ℝ} (conv : Tendsto (releaseRecord j s N) atTop (𝓝 a)) :
    ∃ b, 0 ≤ b ∧ Tendsto (band j s) atTop (𝓝 b) ∧
    Tendsto (fun m : ℕ => (m:ℝ)*|band j s (N+m)-b|) atTop (𝓝 0) ∧
    Tendsto (fun m => used j s N m - 2*(m:ℝ)*b) atTop (𝓝 a) ∧
    (b = 0 ↔ quietAgain (band j s)) := by
  obtain ⟨b,r,x,y⟩ := Serial.asymptotic (serialBand j s N) conv
  have lim : Tendsto (band j s) atTop (𝓝 b) := by
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa only [Nat.add_comm N] using r
  have pos := ge_of_tendsto lim (Eventually.of_forall (bandNonneg j s))
  refine ⟨b,pos,lim,x,y,?_⟩
  constructor
  · rintro rfl ε he n
    obtain ⟨m,hm,h⟩ := ((eventually_ge_atTop n).and (lim.eventually_lt_const he)).exists
    exact ⟨m,hm,h.le⟩
  · intro quiet
    by_contra ne
    have hb := lt_of_le_of_ne pos (Ne.symm ne)
    obtain ⟨n,h⟩ := eventually_atTop.mp (lim.eventually_const_lt (half_lt_self hb))
    obtain ⟨m,hm,k⟩ := quiet (b/2) (by positivity) n
    exact (not_lt_of_ge k) (h m hm)

theorem releaseError {a ε : ℝ} (quiet : quietAgain (band j s))
    (conv : Tendsto (releaseRecord j s N) atTop (𝓝 a)) (n : ℕ)
    (bound : ∀ i, n ≤ i → |releaseRecord j s N i - a| ≤ ε) :
    |used j s N n - a| ≤ ε ∧ (n:ℝ)*band j s (N+n) ≤ ε := by
  obtain ⟨b,_,h,_,_,e⟩ := releaseRate j s N conv
  rw [e.mpr quiet] at h
  have r : Tendsto (fun i => band j s (N+i)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm N] using (tendsto_add_atTop_iff_nat N).mpr h
  simpa only [sub_zero,mul_zero,abs_of_nonneg (bandNonneg j s (N+n))] using
    Serial.rate (serialBand j s N) r n bound

end LightDeflection.Dynamic.Flyby.Modes
