import LightDeflection.LaunchTransfer
noncomputable section
namespace LightDeflection.MaxwellReuse
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseSpeed

def Law (x : ℝ) (U V : ℂ) (q : Trace) :=
  ∀ N, demod x U V q N = Modes.signal x U V q 0 +
    ∑ n ∈ Finset.range N, drive 22 x U V q n

theorem firstCorrection {x : ℝ} {U V : ℂ} {j : CubicSite} {s : ℝ}
    (l : Law x U V (trace j s)) :
    drive 22 x U V (trace j s) 0 = (turn x - 1) * Modes.signal x U V (trace j s) 0 := by
  have a := l 1
  rw [scoreTurn,Finset.sum_range_one] at a
  linear_combination -a

theorem firstSurvives (j : CubicSite) (s x : ℝ) (U V : ℂ) :
    ‖demod x U V (trace j s) 1‖ = ‖Modes.signal x U V (trace j s) 0‖ := by
  rw [scoreTurn,norm_mul,turnNorm,one_mul]

theorem absoluteFails {y : ℝ} (h : High y) {U V : ℂ} {j : CubicSite} {s : ℝ}
    (l : Law (-y) U V (trace j s)) (nz : Modes.signal (-y) U V (trace j s) 0 ≠ 0)
    (N : ℕ) (p : 0 < N) :
    ‖Modes.signal (-y) U V (trace j s) 0‖ <
      ∑ n ∈ Finset.range N, ‖drive 22 (-y) U V (trace j s) n‖ := by
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=fun n => ‖drive 22 (-y) U V (trace j s) n‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr p))
  rw [firstCorrection l,norm_mul]
  exact lt_mul_of_one_lt_left (norm_pos_iff.mpr nz) (largeRotation h)

theorem signedSurvival {x : ℝ} {U V : ℂ} {j : CubicSite} {s : ℝ}
    (l : Law x U V (trace j s))
    (hs : Summable (fun n => drive 22 x U V (trace j s) (n+1))) :
    let q := trace j s
    let z := turn x * Modes.signal x U V q 0
    let w := ∑' n, drive 22 x U V q (n+1)
    Tendsto (demod x U V q) atTop (𝓝 (z+w)) ∧
      (z+w ≠ 0 ↔ w ≠ -z) ∧
      (‖w‖ < ‖Modes.signal x U V q 0‖ → z+w ≠ 0) := by
  intro q z w
  have e : Summable (drive 22 x U V q) := (summable_nat_add_iff 1).mp hs
  have a := (persists l e).1
  have b : Modes.signal x U V q 0 + ∑' n, drive 22 x U V q n = z+w := by
    rw [e.tsum_eq_zero_add,firstCorrection l]
    unfold z w
    ring
  refine ⟨b ▸ a,?_,?_⟩
  · rw [add_comm z, ne_eq,add_eq_zero_iff_eq_neg]
  · intro p c
    have r : w = -z := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans c)
    rw [r,norm_neg] at p
    unfold z at p
    rw [norm_mul,turnNorm,one_mul] at p
    exact lt_irrefl _ p

/-- Exact homogeneous comparison with the measured two incident layers. -/
def pairStep (u v : ℂ × ℂ) : ℂ × ℂ :=
  (star alpha * (Modes.A 22*v.1 + Modes.C 22*v.2 - star alpha*u.1),
   star beta * (Modes.B 22*v.2 + Modes.C 22*v.1 - star beta*u.2))

def uniformData : ℕ → ℂ × ℂ
  | 0 => (alpha * (vac*2),0)
  | 1 => (2,0)
  | n+2 => pairStep (uniformData n) (uniformData (n+1))

def control : Trace := ⟨fun n => (uniformData n).1,fun n => (uniformData n).2⟩

theorem homogeneous (n : ℕ) : Modes.residual 22 control n = (0,0) := by
  have a : alpha * star alpha = 1 := (mul_comm _ _).trans reference_rotors.1
  have b : beta * star beta = 1 := (mul_comm _ _).trans reference_rotors.2.1
  simp only [Modes.residual,control,uniformData,pairStep,← mul_assoc alpha,
    ← mul_assoc beta,a,b,one_mul,sub_self]

theorem controlSurvival {x : ℝ} (h : seen 22 x) :
    ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧
      (∀ j s, Modes.signal x U V control 0 = Modes.signal x U V (trace j s) 0) ∧
      (∀ n, demod x U V control n = Modes.signal x U V control 0) ∧
      Tendsto (demod x U V control) atTop (𝓝 (Modes.signal x U V control 0)) ∧
      Modes.signal x U V control 0 ≠ 0 := by
  obtain ⟨U,V,hu,hv,law,hit⟩ := forcedScore h
  have z : drive 22 x U V control = fun _ => 0 := by funext n; simp [drive,homogeneous]
  have nz : Modes.signal x U V control 0 ≠ 0 :=
    hit _ (2:ℂ) launchBand.le (by norm_num)
  have sm : Summable (drive 22 x U V control) := by rw [z]; exact summable_zero
  obtain ⟨a,b⟩ := persists (law control) sm
  have c := b (by rw [z,tsum_zero,norm_zero]; exact norm_pos_iff.mpr nz)
  refine ⟨U,V,hu,hv,?_,?_,by simpa [z] using a,by simpa [z] using c⟩
  · intro j s
    obtain ⟨p,q,r,t⟩ := start j s
    unfold Modes.signal
    rw [p,q,r,t]; rfl
  · intro n; rw [law,z]; simp

end LightDeflection.MaxwellReuse
