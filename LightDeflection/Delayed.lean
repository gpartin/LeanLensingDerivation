import LightDeflection.ExitBalance
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- In the third update, changes in the rear sample can affect chi
before they affect the matter field on the occupied side. -/
structure MatchedFront (q r : History) (j : CubicSite) : Prop where
  freeQ : Stage1.FreelyEvolves Wave.tick q
  freeR : Stage1.FreelyEvolves Wave.tick r
  prev : ∀ i, depth j < depth i → same (q 0) (r 0) i
  now : ∀ i, depth j-1 ≤ depth i → same (q 1) (r 1) i
  emptyQ : ∀ i, depth i ≤ depth j → (q 2).psi i = 0
  emptyR : ∀ i, depth i ≤ depth j → (r 2).psi i = 0

variable {q r : History} {j : CubicSite}

theorem MatchedFront.two (h : MatchedFront q r j) (i : CubicSite) (hi : depth j < depth i) :
    same (q 2) (r 2) i := by
  rw [forced h.freeQ 0,forced h.freeR 0]
  apply locality _ (h.prev i hi) (h.now i (by omega))
  intro d
  apply h.now
  rw [stepDepth]
  have := (bounds d).1
  omega

theorem MatchedFront.area (h : MatchedFront q r j) : W (q 2) = W (r 2) := by
  funext i
  by_cases hi : depth j < depth i
  · rw [W, Stage1.InfiniteDynamics.W,W, Stage1.InfiniteDynamics.W,(h.two i hi).1,(h.two i hi).2]
  · funext k
    fin_cases k <;> simp [wedge,h.emptyQ i (le_of_not_gt hi),
      h.emptyR i (le_of_not_gt hi)]

theorem MatchedFront.matter (h : MatchedFront q r j) (i : CubicSite) (hi : depth j < depth i) :
    (q 3).psi i = (r 3).psi i := by
  rw [forced h.freeQ 1,forced h.freeR 1]
  simp only [advance_formula,h.area,(h.two i hi).1,(h.two i hi).2,(h.now i (by omega)).1]

theorem MatchedFront.three (h : MatchedFront q r j) (i : CubicSite) (hi : depth j+2 < depth i) :
    same (q 3) (r 3) i := by
  rw [forced h.freeQ 1,forced h.freeR 1]
  apply locality _ (h.now i (by omega)) (h.two i (by omega))
  intro d
  apply h.two
  rw [stepDepth]
  have := (bounds d).1
  omega

private theorem vacant {s : ℝ} {u : ℂ} (h : Starting q j s u) (i : CubicSite)
    (a : (q 0).psi i = 0) (b : (q 1).psi i = 0) : (q 2).psi i = 0 := by
  have l : lap (0 : CubicSite → C3) i = 0 := by funext k; simp [Stage1.InfiniteDynamics.lap,
    scalarC19Laplacian]
  rw [forced h.free 0]
  funext k
  fin_cases k <;> simp [advance_formula,advanceRow_formula,a,b,kickP_formula,c3Add,c3ScaleReal,
    h.flat,l,adj_formula]

theorem rearDelay (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) :
    MatchedFront (along a e j s) (against a e j s) j := by
  have x := initial a e (tandemTip j) s
  have y := reversedStart a e j s
  have head : (backwards (depth j) (beam a e) 1).chi j = (beam a e 1).chi j := by
    have eq : waveAngle e 1 (invertAt (depth j) j) = waveAngle e 1 j := by
      simp [waveAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,direction,invertAt,depth]
      ring
    change Wave.carrier (mode a) (waveAngle e 1 (invertAt (depth j) j)) =
      Wave.carrier (mode a) (waveAngle e 1 j)
    rw [eq]
  refine ⟨x.free,y.free,?_,?_,?_,?_⟩
  · intro i hi
    simp [along,runHead,packet,against,oppositeRun,releaseWave,same,cross,join,
      Stage1.InfiniteDynamics.evolve,not_le.mpr hi]
  · intro i hi
    have ne : i ≠ back j := fun h => by rw [h,retreat] at hi; omega
    by_cases hit : i = j
    · subst i
      simp [along,runHead,packet,against,oppositeRun,releaseWave,same,cross,join,source,
        Stage1.InfiniteDynamics.evolve,
        truncateWave,prepared,tandem,head]
    · simp [along,runHead,packet,against,oppositeRun,releaseWave,same,cross,join,source,
      Stage1.InfiniteDynamics.evolve,
        truncateWave,prepared,tandem,ne,hit]
  · intro i hi
    apply vacant x <;> simp [packet,cross,Stage1.InfiniteDynamics.evolve,join,source,prepared,hi]
  · intro i hi
    apply vacant y <;> simp [against,oppositeRun,releaseWave,cross,Stage1.InfiniteDynamics.evolve,
      join,truncateWave,hi]

end LightDeflection.Dynamic
