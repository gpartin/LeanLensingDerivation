import LightDeflection.PhaseTimer
noncomputable section
namespace LightDeflection.EntranceTiming
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 700000

/-- Fixed geometry under refinement. A phase mark, not a switched-on message.
The same finite aperture covers a prescribed observation window. -/
def launchPatch (j : CubicSite) (n : ℕ) :=
  insert j (reach (tandem (nose j n)) (19*n))
def entryPlane (j : CubicSite) (n : ℕ) := depth (nose j n)+2*((19*n:ℕ):ℤ)
def trial (a : Launch) (j : CubicSite) (s : ℝ) (n : ℕ) :=
  packet a (pitchStep n) (launchPatch j n) (entryPlane j n) s

def marker (q : History) (j i : CubicSite) (k : ℕ) :=
  turnIm ((q k).chi i 0) ((q 0).chi j 0)

theorem covered (j : CubicSite) (n k : ℕ) (hk : k ≤ 19*n) :
    reach (tandem (nose j n)) k ⊆ launchPatch j n ∧
    ∀ i ∈ reach (tandem (nose j n)) k, depth i ≤ entryPlane j n := by
  constructor
  · exact Finset.Subset.trans (reachMono _ hk) (Finset.subset_insert _ _)
  intro i h
  have z := narrow (nose j n) (reachMono _ hk h)
  have nz := abs_nonneg (lateral i - lateral (nose j n))
  unfold entryPlane
  omega

theorem markLaw (a : Launch) (j : CubicSite) (s : ℝ)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ 19*n) :
    marker (trial a j s n) j (nose j n) k = a.amp^2 * Real.sin (2 - k*stepAngle n) := by
  have u : depth j ≤ entryPlane j n := by rw [entryPlane,atDepth]; omega
  have r : (trial a j s n 0).chi j = (beam a (pitchStep n) 0).chi j := by
    simp [trial,packet,cross,evolve,LightDeflection.Dynamic.join,source,prepared,u,launchPatch]
  have p := (patchMatch a (pitchStep n) _ _ s k _ (covered j n k hk).1
    (covered j n k hk).2 (nose j n) (by simp [tandem])).1.2
  have e : waveAngle (pitchStep n) k (nose j n) - waveAngle (pitchStep n) 0 j =
      2 - k*stepAngle n := by
    have atSite (m : ℕ) (i : CubicSite) : waveAngle (pitchStep n) m i =
        pitchStep n*(depth i:ℝ) - m*stepAngle n := by
      simp [waveAngle,stepAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,
        LightDeflection.Dynamic.direction,depth]
      ring
    rw [atSite,atSite,atDepth]
    push_cast
    unfold pitchStep mesh
    have z : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [marker,r,trial,p,planeTurn,e]

theorem firstMark (a : Launch) (j : CubicSite) (s : ℝ) :
    ∀ᶠ n in atTop,
      let q := trial a j s n
      let i := nose j n
      (∀ k < waitSteps n, 0 < marker q j i k) ∧
      marker q j i (waitSteps n) ≤ 0 ∧
      (∀ k ≤ waitSteps n, tickRate q k i = 1) := by
  filter_upwards [stepWindow,guard] with n step h
  obtain ⟨hn,hp,hpi⟩ := step
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [markLaw a j s hn (hk.le.trans h)]
    apply mul_pos (sq_pos_of_ne_zero a.lit)
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact sub_pos.mpr ((lt_div_iff₀ hp).mp (Nat.lt_ceil.mp hk))
    · linarith [Real.pi_gt_three,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hp.le]
  · rw [markLaw a j s hn h]
    have v : 2 ≤ (waitSteps n:ℝ)*stepAngle n := (div_le_iff₀ hp).mp (Nat.le_ceil _)
    have w := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 2 / stepAngle n)) hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at w
    change (waitSteps n:ℝ)*stepAngle n < _ at w
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    rw [← neg_sub, Real.sin_neg]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · intro k hk
    have z := covered j n k (hk.trans h)
    exact (launchClock a _ _ _ s k _ z.1 z.2).1

def elapsed (q : History) (i : CubicSite) (n k : ℕ) :=
  pitchStep n * Wave.tick * ∑ t ∈ Finset.range k, tickRate q t i

def detection (q : History) (j i : CubicSite) : ℕ := by
  classical
  exact if h : ∃ k, marker q j i k ≤ 0 then Nat.find h else 0

/-- Measured from the sign of the pair of field samples and the accumulated
receiver clock. The baseline uses the Maxwell coordinate convention. -/
theorem measuredTransit (a : Launch) (j : CubicSite) (s : ℝ) :
    Tendsto (fun n => Real.sqrt 2 /
      elapsed (trial a j s n) (nose j n) n (detection (trial a j s n) j (nose j n)))
      atTop (𝓝 (Real.sqrt 12)) := by
  classical
  apply timedVacuum.congr'
  filter_upwards [firstMark a j s] with n h
  let q := trial a j s n
  let i := nose j n
  have hit : ∃ k, marker q j i k ≤ 0 := ⟨waitSteps n,h.2.1⟩
  have e : detection q j i = waitSteps n := by
    unfold detection
    rw [dite_eq_left hit]
    apply le_antisymm (Nat.find_min' hit h.2.1)
    exact le_of_not_gt fun early => (h.1 _ early).not_ge (Nat.find_spec hit)
  change _ = Real.sqrt 2 / elapsed q i n (detection q j i)
  have c : (∑ t ∈ Finset.range (waitSteps n), tickRate q t i) = (waitSteps n:ℝ) := by
    calc
      _ = ∑ _t ∈ Finset.range (waitSteps n), (1:ℝ) :=
        Finset.sum_congr rfl (fun t ht => h.2.2 t (Finset.mem_range.mp ht).le)
      _ = _ := by simp
  rw [e, elapsed,c]
  rfl

end LightDeflection.EntranceTiming
