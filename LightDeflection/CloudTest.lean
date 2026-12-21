import LightDeflection.CloudResponse
import LightDeflection.CloudRetention
import LightDeflection.CloudLaunch
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Nonzero transverse charge and forced turning do not impose any
positive lower bound on the finite-window weak source response. -/
theorem stage15C (j : CubicSite) (f g u : Shape) (hg : g j ≠ 0) (N : ℕ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t < 1/19 ∧
      (∀ n ∈ Finset.range (N+1),
        ∃ d : ℝ, HasDerivAt (fun s => responseAt j f g u n (t,s)) d 0 ∧ |d| < a) ∧
      ∀ᶠ s : ℝ in 𝓝 0,
        amount {j} (trial j f g t s) (reference s f g) = 1 ∧
        ¬straight (trial j f g t s 2) ∧ ¬scalarRow (trial j f g t s) 0 j ∧
        ∀ n ∈ Finset.range (N+1), departure j f g n (t,s) < b ∧
          1-b < trialExcess j f g t s n j := by
  have line : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have near := line.eventually (concentrated j f g N hb).eventually_nhds
  have pick := ((weakAcceleration j f g u N ha).and
    (near.and (gt_mem_nhds (show (0:ℝ) < 1/19 by norm_num)))).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,d,e,small⟩ := (pos.and pick).exists
  refine ⟨t,ht,small,d,?_⟩
  have vert : Tendsto (fun s : ℝ => (t,s)) (𝓝 0) (𝓝 (t,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [vert.eventually e,environment] with s h hs
  obtain ⟨p,r⟩ := bothTurn j f g hs.1 (show 0 < t from ht).ne' hg
  exact ⟨splitAmount j f g t hs.1 (hs.2 _ _).2,p,r,fun n hn =>
    ⟨h n hn,coreRemains j f g n (t,s) (h n hn)⟩⟩

/-- Any fixed positive conversion from a weak-source acceleration slope
to a dimensionless magnitude admits preparations below the surface band. -/
theorem belowSurface (j : CubicSite) (f g u : Shape) (hg : g j ≠ 0) (N : ℕ)
    {L : ℝ} (hL : 0 < L) :
    ∃ t : ℝ, 0 < t ∧ t < 1/19 ∧
      (∀ n ∈ Finset.range (N+1),
        ∃ d : ℝ, HasDerivAt (fun s => responseAt j f g u n (t,s)) d 0 ∧
          |d|/L < 0.34288 ∧ |d|/L < localRatio) ∧
      ∀ᶠ s : ℝ in 𝓝 0, ∀ n ∈ Finset.range (N+1), 0.99 < trialExcess j f g t s n j := by
  obtain ⟨t,ht,small,r,k⟩ := stage15C j f g u hg N
    (show 0 < 0.34288 * L by positivity) (show (0:ℝ) < 0.01 by norm_num)
  refine ⟨t,ht,small,?_,?_⟩
  · intro n hn
    obtain ⟨d,a,b⟩ := r n hn
    have m := (div_lt_iff₀ hL).mpr b
    exact ⟨d,a,m,m.trans ratioBounds.1⟩
  · filter_upwards [k] with s p
    intro n hn
    linarith [(p.2.2.2 n hn).2]

end LightDeflection.Matter
