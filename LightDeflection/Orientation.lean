import LightDeflection.Calibration
import LightDeflection.Routes
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Spatial inversion about a point on the launch plane. -/
def invertAt (c : ℤ) (i : CubicSite) : CubicSite := ![0,c,c] - i
def inversion (c : ℤ) (x : Q) : Q := ⟨x.psi ∘ invertAt c,x.chi ∘ invertAt c⟩
def backwards (c : ℤ) (q : History) : History := inversion c ∘ q

def revPerm : Equiv.Perm C19Neighbor :=
  ⟨c19Reverse,c19Reverse,by decide,by decide⟩

theorem invertedNeighbor (c : ℤ) (i : CubicSite) (d : C19Neighbor) :
    invertAt c (nb i d) = nb (invertAt c i) (c19Reverse d) := by
  funext k
  change ![0,c,c] k - (i k + c19Coord k d) = ![0,c,c] k - i k + c19Coord k (c19Reverse d)
  rw [c19_reverse_coord]
  ring

theorem invertedLap (c : ℤ) (f : CubicSite → C3) (i : CubicSite) :
    lap (f ∘ invertAt c) i = lap f (invertAt c i) := by
  funext k
  unfold lap Stage1.InfiniteDynamics.lap scalarC19Laplacian
  apply Fintype.sum_equiv revPerm
  intro d
  simp only [Function.comp_apply,show revPerm d = c19Reverse d by rfl,weightBack,
    ← show nb = infiniteGeometry.neighbor from rfl,invertedNeighbor]

theorem reversedFree (c : ℤ) {q : History} (h : Stage1.FreelyEvolves Wave.tick q) :
    Stage1.FreelyEvolves Wave.tick (backwards c q) := by
  intro n
  have eq (x y : Q) : inversion c (advance Wave.tick x y) =
      advance Wave.tick (inversion c x) (inversion c y) := by
    have hw (i) : lap (W (inversion c y)) i = lap (W y) (invertAt c i) :=
      invertedLap c (W y) i
    have hc (i) : lap (inversion c y).chi i = lap y.chi (invertAt c i) := invertedLap _ _ _
    rw [advance_formula, advance_formula]
    apply congrArg₂ (fun p r => (⟨p,r⟩ : Q)) <;> funext i
    · rw [hw]; rfl
    · rw [hw,hc]; rfl
  have step : backwards c q (n+2) = advance Wave.tick (backwards c q n) (backwards c q (n+1)) := by
    simp only [backwards,Function.comp_apply,forced h n,eq]
  rw [step]
  exact native _ _ _

theorem reversedReading (c : ℤ) (q : History) (n : ℕ) (i : CubicSite) :
    reading (backwards c q) n 0 i forward = -reading q n 0 (invertAt c i) forward := by
  rw [reading,reading,← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv revPerm
  intro d
  have f (i j) : feed (backwards c q) n 0 i j = feed q n 0 (invertAt c i) (invertAt c j) := rfl
  have v : forward (c19Reverse d) = -forward d := by
    rw [forward,forward,c19_reverse_coord,c19_reverse_coord]; push_cast; ring
  rw [show revPerm d = c19Reverse d by rfl,current,current,f,f,invertedNeighbor,v,weightBack]
  ring

def truncateWave (q : History) (A : Patch) (n : ℕ) : Q :=
  ⟨fun _ => 0,fun i => if i ∈ A then (q n).chi i else vacuum.chi i⟩
def releaseWave (q : History) (A : Patch) (c : ℤ) (s : ℝ) :=
  cross c (evolve Wave.tick (truncateWave q A 0) (truncateWave q A 1)) (Stage2.history s)

theorem onePlane (a : Launch) (e : ℝ) (c : ℤ) {A : Patch} (flat : ∀ i ∈ A, depth i = c)
    (s : ℝ) :
    releaseWave (backwards c (beam a e)) A c s = packet a e A c s := by
  have eq (n) : truncateWave (backwards c (beam a e)) A n = prepared a e A n := by
    apply congrArg₂ (fun p r => (⟨p,r⟩ : Q)) rfl
    funext i
    by_cases hi : i ∈ A
    · have d := flat i hi
      have ang : waveAngle e n (invertAt c i) = waveAngle e n i := by
        simp [waveAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,direction,invertAt]
        rw [← d,depth]; push_cast; ring
      simp only [ite_eq_left hi]
      change Wave.carrier (mode a) (waveAngle e n (invertAt c i)) = Wave.carrier (mode a) (waveAngle e n i)
      rw [ang]
    · simp only [ite_eq_right hi]
  rw [releaseWave,eq,eq]
  rfl

private theorem reverseSigns (c : ℤ) {q : History}
    (h : Stage1.FreelyEvolves Wave.tick q)
    (pos : ∀ n i, 0 < reading q n 0 i forward) :
    Stage1.FreelyEvolves Wave.tick (backwards c q) ∧
    ∀ n i, 0 < reading q n 0 i forward ∧ reading (backwards c q) n 0 i forward < 0 := by
  refine ⟨reversedFree c h,fun n i => ⟨pos n i,?_⟩⟩
  rw [reversedReading]
  exact neg_neg_of_pos (pos n _)

set_option maxHeartbeats 900000 in
theorem oppositeInputs (a : Launch) (c : ℤ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves Wave.tick (backwards c (beam a e)) ∧
      ∀ n i, 0 < reading (beam a e) n 0 i forward ∧
        reading (backwards c (beam a e)) n 0 i forward < 0 := by
  filter_upwards [planeDirection a] with e he
  exact reverseSigns c (q:=beam a e) (Wave.native_wave (mode a) e) (fun n i => (he n i).2)

end LightDeflection.Dynamic
