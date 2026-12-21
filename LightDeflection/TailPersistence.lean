import LightDeflection.LateResponse
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (cut : ℕ → ℤ)

def wingSurvives (c : ℝ) := ∀ᶠ n : ℕ in atTop,
  2*(c*((n:ℝ)+5))*stripEnergy j s n (cut n) (tipCut j n) ≤
    recentSignal j s n (cut n) (c*((n:ℝ)+5))

theorem responseIff (bath : Bath (Stage2.history s)) (valid : admitsTail j cut)
    {v : ℝ} (hv : 0 < v) (speed : ∀ᶠ n : ℕ in atTop, v*((n:ℝ)+5) ≤ progressAt j cut n) :
    keepsInward (heading j s cut) ↔ ∃ c : ℝ, 0 < c ∧ wingSurvives j s cut c := by
  rw [ownIff j s cut bath valid]
  constructor
  · rintro ⟨b,hb,h⟩
    refine ⟨b*v/3, by positivity, ?_⟩
    filter_upwards [h,speed,valid] with n q p g
    obtain ⟨x,e⟩ := trailLive j s n bath g.1 g.2
    rw [ownHeading,le_div_iff₀ x] at q
    have w := (mul_le_mul_of_nonneg_right p e.le).trans (tailDepth j s n (cut n))
    have t := (mul_le_mul_of_nonneg_left w hb.le).trans q
    rw [← (lateOnly j s n (cut n) _).1]
    linarith only [t,wingLower j s n (cut n) (b*v/3*((n:ℝ)+5)) (by positivity)]
  · rintro ⟨c,hc,h⟩
    refine ⟨c/2, by positivity, ?_⟩
    filter_upwards [h,valid] with n q g
    have x := (trailLive j s n bath g.1 g.2).1
    rw [ownHeading,le_div_iff₀ x]
    rw [← (lateOnly j s n (cut n) _).1] at q
    linarith only [q,wingReverse j s n (cut n) (c*((n:ℝ)+5)) (by positivity),
      mul_le_mul_of_nonneg_left (trailCap j s n (cut n)) hc.le]

def movingFraction (c : ℝ) (n : ℕ) :=
  let r := c*((n:ℝ)+5)
  wingPower j n (cut n) r (laterWave j s (progressAt j cut n + r)) /
    stripEnergy j s n (cut n) (tipCut j n)

theorem necessaryPower (bath : Bath (Stage2.history s)) (valid : admitsTail j cut)
    {v : ℝ} (hv : 0 < v) (speed : ∀ᶠ n : ℕ in atTop, v*((n:ℝ)+5) ≤ progressAt j cut n)
    (h : keepsInward (heading j s cut)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (c/2)^2 ≤ movingFraction j s cut c n := by
  obtain ⟨c,hc,p⟩ := (responseIff j s cut bath valid hv speed).mp h
  refine ⟨c,hc,?_⟩
  filter_upwards [p,valid] with n q g
  exact (le_div_iff₀ (trailLive j s n bath g.1 g.2).2).mpr
    (powerNeed j s n (cut n) g.1 c hc q)

theorem fadeExcludes (bath : Bath (Stage2.history s)) (valid : admitsTail j cut)
    {v : ℝ} (hv : 0 < v) (speed : ∀ᶠ n : ℕ in atTop, v*((n:ℝ)+5) ≤ progressAt j cut n)
    (fade : ∀ c : ℝ, 0 < c → Tendsto (movingFraction j s cut c) atTop (𝓝 0)) :
    ¬ keepsInward (heading j s cut) := by
  intro h
  obtain ⟨c,hc,p⟩ := necessaryPower j s cut bath valid hv speed h
  exact (not_le.mpr (show 0 < (c/2)^2 by positivity)) (ge_of_tendsto (fade c hc) p)


theorem advancing {v : ℝ} (hv : 0 < v) (ht : v < 2)
    (speed : linearRate (progressAt j cut) v) :
    admitsTail j cut ∧ ∀ᶠ n : ℕ in atTop, v/4*((n:ℝ)+5) ≤ progressAt j cut n := by
  unfold linearRate at speed
  have h : ∀ᶠ n : ℕ in atTop, depth j < cut n ∧ cut n + 2 ≤ tipCut j n ∧
      v/4*((n:ℝ)+5) ≤ progressAt j cut n := by
    filter_upwards [speed.eventually_const_lt (half_lt_self hv),
      speed.eventually (gt_mem_nhds (show v < (v+2)/2 by linarith)),
      eventually_ge_atTop (5:ℕ),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/(2-v)))] with n a b d e
    have big : (5:ℝ) ≤ n := by exact_mod_cast d
    have pn : 0 < (n:ℝ) := by linarith
    have t := (div_le_iff₀ (show 0 < 2-v by linarith)).mp e
    have m := (lt_div_iff₀ pn).mp a
    have f := (div_lt_iff₀ pn).mp b
    have p := (mul_pos (half_pos hv) pn).trans m
    have w : (cut n:ℝ) + 2 ≤ (depth j:ℝ) + 2*n := by unfold progressAt at f; linarith
    refine ⟨by exact_mod_cast (sub_pos.mp p),by unfold tipCut; exact_mod_cast w,?_⟩
    linarith only [m,mul_le_mul_of_nonneg_left big hv.le]
  exact ⟨h.mono fun _ g => ⟨g.1,g.2.1⟩,h.mono fun _ g => g.2.2⟩

theorem weakPersistence {v : ℝ} (hv : 0 < v) (ht : v < 2)
    (speed : linearRate (progressAt j cut) v) :
    ∀ᶠ s : ℝ in 𝓝 0,
      (keepsInward (heading j s cut) ↔ ∃ c : ℝ, 0 < c ∧ wingSurvives j s cut c) ∧
      (keepsInward (heading j s cut) →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (c/2)^2 ≤ movingFraction j s cut c n) := by
  obtain ⟨valid,p⟩ := advancing j cut hv ht speed
  filter_upwards [environment] with s hs
  exact ⟨responseIff j s cut hs.1 valid (v:=v/4) (by positivity) p,
    necessaryPower j s cut hs.1 valid (v:=v/4) (by positivity) p⟩

end LightDeflection.Dynamic.Flyby.Modes
