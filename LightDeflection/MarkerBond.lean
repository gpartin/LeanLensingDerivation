import LightDeflection.MarkerMatch
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

def contrast (n : ℕ) (s : ℝ) (k : ℕ) (i : CubicSite) :=
  Carrier.amp (sample n false s) k i - Carrier.amp (sample n true s) k i

theorem initialReverse (n : ℕ) (s : ℝ) (i j : CubicSite) :
    let f := Carrier.amp (sample n false s)
    let r := Carrier.amp (sample n true s)
    Modes.imbalance (r 0 i) (r 1 i) (r 0 j) (r 1 j) =
    -Modes.imbalance (f 0 i) (f 1 i) (f 0 j) (f 1 j) := by
  dsimp only [Modes.imbalance]
  rw [swapNorm (Carrier.amp (sample n true s) 1 j) (Carrier.amp (sample n true s) 0 i),
    distanceFlip,distanceFlip,
    swapNorm (Carrier.amp (sample n false s) 1 i) (Carrier.amp (sample n false s) 0 j),
    swapNorm (Carrier.amp (sample n false s) 1 j) (Carrier.amp (sample n false s) 0 i)]
  ring

theorem firstTransfer (n : ℕ) (s : ℝ) (i : CubicSite) (h : depth i = 1) :
    contrast n s 2 i = Dynamic.gain * contrast n s 1 (back i) ∧
    (sample n false s 2).psi i = (sample n true s 2).psi i := by
  obtain ⟨u,v⟩ := commonLayers n s 0 i (by omega)
  have other (d : C19Neighbor) (hd : d ≠ 14) :=
    (commonLayers n s 0 (nb i d) (by
      rw [stepDepth]; have := (Dynamic.bounds d).2.2 hd; omega)).2
  have eq {x y : Q} {j} (t : same x y j) : W x j = W y j := by rw [W,W,t.1,t.2]
  have z (r) : W (sample n r s 1) (back i) = 0 := by
    have p : (sample n r s 1).psi (back i) = 0 := by
      simp [sample,releaseWave,cross,evolve,Dynamic.join,retreat,h,truncateWave]
    funext l
    fin_cases l <;> simp [W,p,wedge]
  have dw := localLap (eq v) (fun d => by
    by_cases b : d = 14
    · subst d
      exact (z false).trans (z true).symm
    · exact eq (other d b))
  have dr := oneBond v.2 (fun d hd => (other d hd).2) 0
  unfold contrast Carrier.amp
  rw [forced (sampleFree n false s) 0,forced (sampleFree n true s) 0]
  constructor
  · simp only [advance,advanceRow,kickC,c3Add,c3ScaleReal,u.2,v.1,v.2,dw,dr,Dynamic.gain]
    push_cast
    ring
  · simp only [advance,u.1,v.1,v.2,dw]

theorem firstPower (n : ℕ) (s : ℝ) (hn : 0 < n) :
    Complex.normSq (contrast n s 2 (axisCell 1)) =
      (2/361:ℝ)^2 * (4 * Real.sin (pitchStep n)^2) := by
  have box : back (axisCell 1) ∈ aperture 76 n := by
    rw [inBox]
    intro k
    have l : |back (axisCell 1) k| ≤ 1 := by revert k; decide
    omega
  have d : depth (back (axisCell 1)) = -1 := by rw [retreat,axisDepth]; norm_num
  rw [(firstTransfer n s _ (axisDepth 1)).1,map_mul]
  have g : Complex.normSq Dynamic.gain = (2/361:ℝ)^2 := by
    norm_num [Dynamic.gain,Wave.tick,ApprovedLight.step,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  rw [g,contrast,initialAmp n 1 (.inr rfl),initialAmp n 1 (.inr rfl)]
  simp only [phase,d,box,and_true,show (-1:ℤ) ≤ 0 by decide,ite_true,Bool.false_eq_true,
    ite_false,Int.cast_neg,Int.cast_one,mul_neg,mul_one,neg_neg,toneDiff]
  rw [show -pitchStep n - (1:ℕ)*stepAngle n - (pitchStep n - (1:ℕ)*stepAngle n) =
      -(2*pitchStep n) by ring,Receiver.chord,Real.cos_neg,Real.cos_two_mul]
  linear_combination -4 * (2/361:ℝ)^2 * Real.sin_sq_add_cos_sq (pitchStep n)

theorem directionSeen (n : ℕ) (s : ℝ) (hn : 0 < n) :
    0 < Complex.normSq (contrast n s 2 (axisCell 1)) := by
  rw [firstPower n s hn]
  have p : 0 < pitchStep n := by unfold pitchStep mesh; positivity
  have b : pitchStep n ≤ 1 := by
    unfold pitchStep mesh
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have := Real.sin_pos_of_pos_of_lt_pi p (by linarith [Real.pi_gt_three])
  positivity

end LightDeflection.Marker
