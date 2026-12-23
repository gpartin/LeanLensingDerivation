import LightDeflection.Certificate
import LightDeflection.TwoPlanes
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


theorem tipInput (q : History) {A : Patch} {j : CubicSite} (h : isolated A j) (s : ℝ) :
    Starting (releaseWave q A (depth j) s) j s ((q 1).chi j 0) := by
  refine ⟨free _ _ _,?_,?_,?_,?_⟩
  · intro i hi
    simp [same,releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,not_le.mpr hi]
  · intro i hi
    simp [same,releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,not_le.mpr hi]
  · funext i
    by_cases hi : depth i ≤ depth j
    · funext k; fin_cases k <;> simp [wedge,releaseWave,cross,
      Stage1.InfiniteDynamics.evolve,join,truncateWave,hi]
    · simpa [W, Stage1.InfiniteDynamics.W,releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,
      hi] using axialArea (gravityAxial s 1 i)
  · intro i hi
    by_cases ij : i = j
    · subst i
      simp [releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,truncateWave,h.1]
    · have na : i ∉ A := fun h' => by have := h.2 i h' ij; omega
      by_cases l : depth i ≤ depth j
      · simp [releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,l,truncateWave,na,ij,vacuum]
      · simpa [releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,l,
        ij] using (gravityAxial s 1 i).1


variable {q r : History} {j : CubicSite} {s : ℝ} {u : ℂ}

private theorem firstEmpty (t : Starting q j s u) {i : CubicSite}
    (hi : depth i = depth j + 3) (v : C19Neighbor → ℝ) :
    reading q 0 0 i v = 0 := by
  unfold reading
  apply Finset.sum_eq_zero
  intro d _
  have a := toAxial (t.now i (by omega)) (gravityAxial s 1 i)
  have b := toAxial (t.now (nb i d) (by rw [stepDepth]; have := (bounds d).1; omega))
    (gravityAxial s 1 _)
  rw [current,quiet (q:=q) (n:=0) a,quiet (q:=q) (n:=0) b]
  ring

theorem equalPrefix (a : Starting q j s u) (b : Starting r j s u)
    (hb : Bath (Stage2.history s)) :
    (∀ v, window q (screen j) 2 0 v = window r (screen j) 2 0 v) ∧
    carried q (screen j) sideways = carried r (screen j) sideways := by
  have f (v) : window q (screen j) 2 0 v = window r (screen j) 2 0 v := by
    unfold window
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
    have h := (Finset.mem_filter.mp hd).2
    have h' := endDepth j h
    rw [Finset.mem_range] at hn
    interval_cases n
    · rw [firstEmpty a h',firstEmpty b h']
    · rw [readTwo a hb h,readTwo b hb h,exitExact a hb h,exitExact b hb h,
        otherExact a hb h,otherExact b hb h]
  refine ⟨f,?_⟩
  rw [carried,carried,f,add_right_inj,halfScreen,halfScreen]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
  have h := (Finset.mem_filter.mp hd).2
  rw [echoSite a hb h,echoSite b hb h]

def oppositeRun (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite) (s : ℝ) :=
  releaseWave (backwards (depth j) (beam a e)) A (depth j) s

theorem sameHead (a : Launch) (e : ℝ) (j : CubicSite) :
    (backwards (depth j) (beam a e) 1).chi j 0 = (beam a e 1).chi j 0 := by
  have ang : waveAngle e 1 (invertAt (depth j) j) = waveAngle e 1 j := by
    simp [waveAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,direction,invertAt,depth]
    ring
  change Wave.carrier (mode a) (waveAngle e 1 (invertAt (depth j) j)) 0 =
    Wave.carrier (mode a) (waveAngle e 1 j) 0
  rw [ang]

set_option maxHeartbeats 1000000 in
theorem matched (a : Launch) (e : ℝ) {A : Patch} (h : isolated A j)
    (hb : Bath (Stage2.history s)) :
    let x := runHead a e A j s
    let y := oppositeRun a e A j s
    (∀ v, window x (screen j) 2 0 v = window y (screen j) 2 0 v) ∧
    carried x (screen j) sideways = carried y (screen j) sideways := by
  have t := tipInput (backwards (depth j) (beam a e)) h s
  rw [sameHead] at t
  exact equalPrefix (initial a e h s) t hb

theorem fullContrast {D : Patch} (eq : carried q D sideways = carried r D sideways)
    (p : Summable (squareCost q D sideways)) (n : Summable (squareCost r D sideways)) :
    passed q D sideways (integrated q D sideways) ∧
    passed r D sideways (integrated r D sideways) ∧
    integrated q D sideways - integrated r D sideways =
      ∑' m, (outstanding q D sideways m - outstanding r D sideways m) := by
  have a := p.of_norm_bounded (f:=outstanding q D sideways) (fun m => (costBound _ _ _ m).1)
  have b := n.of_norm_bounded (f:=outstanding r D sideways) (fun m => (costBound _ _ _ m).1)
  refine ⟨(energyEstimate p 0).1,(energyEstimate n 0).1,?_⟩
  rw [integrated,integrated,eq,a.tsum_sub b]
  ring

end LightDeflection.Dynamic
