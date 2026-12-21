import LightDeflection.PulseRatio
import LightDeflection.SharedRange
noncomputable section
namespace LightDeflection.PulseGradient
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseRegulation (half backSide)
open LightDeflection.PulseWake (odd)
open LightDeflection.PulseSlice (old inside forwardRatio)
open LightDeflection.Joint
set_option maxHeartbeats 420000
variable {j : CubicSite}

/-- Reflection in the plane depth = a preserves the lateral label. -/
def across (a : ℤ) (i : CubicSite) : CubicSite := ![i 0, a-i 2, a-i 1]
def gap (a b : ℤ) (i : CubicSite) :=
  greenDiff b i - greenDiff b (across a i)

theorem undo (a : ℤ) : Function.Involutive (across a) := by
  intro i
  funext k
  fin_cases k <;> simp [across]

theorem axis (a : ℤ) (i : CubicSite) : lateral (across a i) = lateral i := by
  simp [across,lateral]

theorem height (a : ℤ) (i : CubicSite) : depth (across a i) = 2*a-depth i := by
  simp [across,depth];ring

theorem signDepth (a b : ℤ) (i : CubicSite) :
    gap a b (across a i) = -gap a b i := by
  rw [gap,gap,undo];ring

theorem signSide (a b : ℤ) (i : CubicSite) :
    gap a b (mirror b i) = -gap a b i := by
  have c : across a (mirror b i) = mirror b (across a i) := by
    funext k; fin_cases k <;> simp [across,mirror] <;> ring
  rw [gap,c,gap]
  simp only [greenDiff,twice];ring

def turnDepth := (Ranging.mirrorPerm.trans flipDir).trans Ranging.mirrorPerm
theorem neighborDepth (a : ℤ) (i : CubicSite) (d : C19Neighbor) :
    across a (nb i d) = nb (across a i) (turnDepth d) := by
  have e : c19Coord 0 (turnDepth d) = c19Coord 0 d ∧
      c19Coord 1 (turnDepth d) = -c19Coord 2 d ∧ c19Coord 2 (turnDepth d) = -c19Coord 1 d := by
    revert d; decide
  funext k
  fin_cases k <;> simp [across,stepAt,e.1,e.2.1,e.2.2] <;> ring

theorem differenceLaw {a b : ℤ} (ha : a < 0) (hb : 0 < b) {i : CubicSite}
    (u : a < depth i) (v : lateral i < b) :
    0 ≤ radialLaplacian infiniteGeometry (gap a b) i := by
  have w (d) : c19Weight (turnDepth d) = c19Weight d := by fin_cases d <;> rfl
  have q : radialLaplacian infiniteGeometry (greenDiff b ∘ across a) i =
      radialLaplacian infiniteGeometry (greenDiff b) (across a i) := by
    unfold radialLaplacian
    apply Fintype.sum_equiv turnDepth
    intro d
    simp only [Function.comp_apply,normalizedWeight,w,
      ← show nb = infiniteGeometry.neighbor from rfl,neighborDepth]
  have h : across a i ≠ 0 := by
    intro e
    have k := height a i
    rw [e,show depth 0 = 0 by rfl] at k
    omega
  rw [greenEquation hb _ (by rwa [axis]),ite_eq_right h] at q
  have t : radialLaplacian infiniteGeometry (gap a b) i =
      radialLaplacian infiniteGeometry (greenDiff b) i -
      radialLaplacian infiniteGeometry (greenDiff b ∘ across a) i := by
    unfold radialLaplacian
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [gap,Function.comp_apply]
    ring
  rw [t,q,greenEquation hb _ v]
  split <;> norm_num

theorem neighborMin {a b : ℤ} {i : CubicSite}
    (u : a < depth i) (v : lateral i < b) (p : gap a b i < 0)
    (low : ∀ k, a < depth k → lateral k < b → gap a b i ≤ gap a b k)
    (d : C19Neighbor) : gap a b i ≤ gap a b (nb i d) := by
  rcases lt_trichotomy (depth (nb i d)) a with t|t|t
  · have hd : d = 14 := by
      by_contra e
      rw [stepDepth] at t
      have := (Dynamic.bounds d).2.2 e
      omega
    subst d
    have z : nb i 14 = across a i := by
      simp only [depth,stepAt] at u t
      norm_num [c19Coord] at t
      funext k;fin_cases k <;> norm_num [across,stepAt,c19Coord] <;> omega
    rw [z,signDepth];linarith
  · have e : across a (nb i d) = nb i d := by
      unfold depth at t
      funext k;fin_cases k <;> simp [across] <;> omega
    have h := signDepth a b (nb i d)
    rw [e] at h
    linarith
  rcases lt_trichotomy (lateral (nb i d)) b with l|l|l
  · exact low _ t l
  · have h := signSide a b (nb i d)
    rw [fixedMirror l] at h
    linarith
  · have e : c19Coord 1 d-c19Coord 2 d ≤ 2 ∧
        (c19Coord 1 d-c19Coord 2 d = 2 → d = 16) :=
      (show ∀ d, c19Coord 1 d-c19Coord 2 d ≤ 2 ∧
        (c19Coord 1 d-c19Coord 2 d = 2 → d = 16) by decide) d
    simp only [lateral,stepAt] at v l
    have hd : d = 16 := e.2 (by omega)
    subst d
    have z : nb i 16 = mirror b i := by
      funext k;fin_cases k <;> norm_num [mirror,stepAt,c19Coord] <;> omega
    rw [z,signSide];linarith

theorem quadrant {a b : ℤ} (ha : a < 0) (hb : 0 < b) (l : CubicSite)
    (hl : a < depth l) (bl : lateral l < b) : 0 ≤ gap a b l := by
  by_contra! neg
  have m := (Function.Involutive.injective (twice b)).tendsto_cofinite
  have n := (undo a).injective.tendsto_cofinite
  have g : Tendsto (greenDiff b) cofinite (𝓝 0) := by
    unfold greenDiff
    simpa [Function.comp_def] using Stage2.kernel_decay.sub (Stage2.kernel_decay.comp m)
  have decay : Tendsto (gap a b) cofinite (𝓝 0) := by
    unfold gap
    simpa [Function.comp_def] using g.sub (g.comp n)
  have small : Set.Finite {k | a < depth k ∧ lateral k < b ∧ gap a b k ≤ gap a b l} := by
    have h := Filter.eventually_cofinite.mp (decay.eventually (lt_mem_nhds neg))
    exact h.subset fun k hk => not_lt.mpr hk.2.2
  obtain ⟨k,hk,bot⟩ := small.toFinset.exists_min_image (gap a b)
    ⟨l,small.mem_toFinset.mpr ⟨hl,bl,le_rfl⟩⟩
  obtain ⟨i,hi,last⟩ := (small.toFinset.filter (fun x => gap a b x = gap a b k)).exists_max_image
    depth ⟨k,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
  obtain ⟨mem,e⟩ := Finset.mem_filter.mp hi
  obtain ⟨u,v,z⟩ := small.mem_toFinset.mp mem
  have low (s) (h : a < depth s) (r : lateral s < b) : gap a b i ≤ gap a b s := by
    by_cases p : gap a b s ≤ gap a b l
    · rw [e];exact bot s (small.mem_toFinset.mpr ⟨h,r,p⟩)
    · exact z.trans (le_of_not_ge p)
  have f := differenceLaw ha hb u v
  unfold radialLaplacian at f
  change 0 ≤ ∑ d, normalizedWeight d * (gap a b i - gap a b (nb i d)) at f
  have w (d) : 0 < normalizedWeight d := div_pos (wPos _) (by norm_num)
  have c (d) : normalizedWeight d * (gap a b i - gap a b (nb i d)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (w d).le
      (sub_nonpos.mpr (neighborMin u v (z.trans_lt neg) low d))
  have r := (Finset.sum_eq_zero_iff_of_nonpos (fun d _ => c d)).mp
    (le_antisymm (Finset.sum_nonpos fun d _ => c d) f) 17 (Finset.mem_univ _)
  have y : gap a b i = gap a b (lead i) := sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left (w 17).ne')
  have s : lateral (lead i) = lateral i := by simp [lead,lateral,stepAt,c19Coord]
  have x := last (lead i) (Finset.mem_filter.mpr ⟨small.mem_toFinset.mpr
    ⟨by rw [leadDepth];omega,by rwa [s],by rwa [← y]⟩,y.symm.trans e⟩)
  rw [leadDepth] at x;omega

theorem upstream {b : ℤ} (hb : 0 < b) (i : CubicSite)
    (hi : depth i < 0) (l : lateral i < b) :
    greenDiff b (back i) ≤ greenDiff b i := by
  have t := quadrant (a:=depth i-1) (by omega) hb i (by omega) l
  have e : across (depth i-1) i = back i := by
    funext k;fin_cases k <;> norm_num [back,across,depth,stepAt,c19Coord] <;> omega
  rw [gap,e] at t
  exact sub_nonneg.mp t

theorem order (j i : CubicSite) (hj : 0 < lateral j) (h : depth i < 0) :
    arm (lateral j) i * half j i ≤ arm (lateral j) i * half j (back i) := by
  have key (l : CubicSite) (a : depth l < 0) (b : lateral l < lateral j) :
      half j (back l) ≤ half j l := by
    rw [PulseRegulation.halfGreen j l a,PulseRegulation.halfGreen j _ (by rw [retreat];omega)]
    exact mul_le_mul_of_nonneg_left (upstream hj l a b) (by norm_num [Stage2.slope])
  rcases lt_trichotomy (lateral i) (lateral j) with l|l|l
  · exact mul_le_mul_of_nonpos_left (key i h l)
      (sub_nonpos.mpr (by exact_mod_cast l.le))
  · simp [arm,l]
  · have a : lateral (mirror (lateral j) i) < lateral j := by
      simp [lateral,mirror] at l ⊢; omega
    have b := key _ (by rwa [sameDepth]) a
    have k : mirror (lateral j) (back i) = back (mirror (lateral j) i) :=
      mirroredNeighbor (lateral j) i 14
    rw [← k,half,half,twice,twice] at b
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast l.le))
    unfold half
    linarith

open LightDeflection.PulseOverlap (z signal phase incident)
theorem factor : 423/361 ≤ PulseSlice.factor := by
  unfold PulseSlice.factor
  linarith only [Stability.bathRange.1]

theorem localSignal (j i : CubicSite) (hj : 0 < lateral j) (hi : depth i = depth j+5)
    (far : depth j+6 < 0) :
    0.2 * (arm (lateral j) i * dotR (z j i) (odd j 3 (back i))) ≤ PulseOverlap.along j i ∧
    PulseOverlap.along j i ≤ 0.0108 * (arm (lateral j) i * dotR (z j i) (odd j 3 (back i))) := by
  have lo : depth (back i) = depth j+3 := by rw [retreat,hi];omega
  have d : 4*PulseSlice.factor*361*dotR (z j i) (odd j 3 (back i)) =
      ‖z j i‖^2 * (2*half j (back i) + half j (back (back i))) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact PulseRegulation.priorExact j (back i) lo
  have a := order j i hj (by omega)
  have b := order j (back i) hj (by omega)
  have c := PulseRegulation.sideBound j i hj (by omega)
  have f := PulseRegulation.sideBound j (back i) hj (by omega)
  have t := PulseRegulation.weighted j (back i) hj
  have u : arm (lateral j) (back i) = arm (lateral j) i := by rw [arm,arm,backSide]
  rw [u] at b f t
  have n := sq_nonneg ‖z j i‖
  have e := congrArg (fun x : ℝ => arm (lateral j) i * x) d
  have p : arm (lateral j) i * dotR (z j i) (odd j 3 (back i)) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0 < PulseSlice.factor by linarith only [factor])
    linarith only [e,mul_nonpos_of_nonneg_of_nonpos n t,mul_le_mul_of_nonneg_left f n]
  unfold PulseOverlap.along PulseOverlap.signal
  rw [PulseOverlap.pairProjection,show (phase j i).re =
    ((3/2)*half j i + half j (back i))/2 by simp [PulseOverlap.phase,PulseOverlap.link]]
  constructor <;> linarith only [e,mul_le_mul_of_nonneg_left a n,mul_le_mul_of_nonneg_left b n,
    mul_le_mul_of_nonneg_left c n,mul_le_mul_of_nonneg_left f n,
    mul_le_mul_of_nonpos_right factor p,mul_le_mul_of_nonpos_right PulseRegulation.factorBounds.2 p,p]

theorem signalBounds (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    0.2 * old j ≤ incident j (signal j) ∧ incident j (signal j) ≤ 0.0108 * old j := by
  rw [PulseSlice.oldLayer]
  unfold incident PulseSlice.layer
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _ <;> split
  · next h => exact (localSignal j i hj h far).1
  · simp
  · next h => exact (localSignal j i hj h far).2
  · simp

theorem signedFar (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    0.025 * old j ≤ PulseOverlap.farPart j ∧
    PulseOverlap.farPart j ≤ 0.00058 * old j := by
  have n := PulseSlice.firstNeg j hj
  obtain ⟨l,u⟩ := PulseSlice.rangeBound j hj far
  rw [le_div_iff_of_neg n] at l
  rw [div_le_iff_of_neg n] at u
  have d : inside j ≤ 0 := by linarith only [l,n]
  obtain ⟨a,b⟩ := signalBounds j hj far
  obtain ⟨c,e⟩ := PulseRatio.projectedSum j hj
  unfold PulseOverlap.farPart PulseRegulation.farPart PulseOverlap.sourceOut
  constructor <;> linarith only [n,l,u,a,b,c,e,mul_le_mul_of_nonpos_right factor d,
    mul_le_mul_of_nonpos_right PulseRegulation.factorBounds.2 d]

def boost (j : CubicSite) := (forwardRatio j-9) * (-PulseOverlap.farPart j)
def unit (j : CubicSite) := (forwardRatio j-9) * (-old j)
theorem inwardPart (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    0 < 0.00058 * unit j ∧ 0.00058 * unit j ≤ boost j ∧ boost j ≤ 0.025 * unit j := by
  have m := sub_pos.mpr (PulseRatio.ratio j)
  obtain ⟨a,b⟩ := signedFar j hj far
  unfold unit boost
  refine ⟨mul_pos (by norm_num) (mul_pos m (neg_pos.mpr (PulseSlice.firstNeg j hj))),?_,?_⟩ <;>
    linarith only [mul_le_mul_of_nonneg_left a m.le,mul_le_mul_of_nonneg_left b m.le]

theorem actual (j : CubicSite) (far : depth j+6 < 0) :
    PulseInteractions.test j = PulseOverlap.balance j 9 + boost j + PulseOverlap.remainder j := by
  rw [PulseRatio.combined j far,PulseRatio.adjustment,(PulseOverlap.records j far).2,
    PulseRatio.residualNine,boost,PulseOverlap.remainder,PulseOverlap.farRest]
  ring

theorem baseRange (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    4.51 * old j ≤ PulseOverlap.balance j 9 ∧
    PulseOverlap.balance j 9 < 0.009 * old j := by
  refine ⟨?_,PulseRatio.signedBase j hj far⟩
  have n := PulseSlice.firstNeg j hj
  have m := (PulseSlice.rangeBound j hj far).2
  rw [div_le_iff_of_neg n] at m
  have a := (signalBounds j hj far).1
  have b := (PulseOverlap.sourceBounds j hj far)
  have c : PulseOverlap.sourceOut j ≤ 0 := b.2.2.trans
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) b.1.le)
  unfold PulseOverlap.balance PulseOverlap.nearPart PulseOverlap.farPart
    PulseRegulation.nearPart PulseRegulation.farPart PulseOverlap.sourceIn
  linarith only [n,m,a,c,(PulseRegulation.layerBounds j hj far).1,
    mul_le_mul_of_nonpos_right PulseRegulation.factorBounds.2 n.le]

theorem netRange (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    4.51 * old j + 0.00058 * unit j - PulseInteractions.limit j ≤ PulseInteractions.test j ∧
    PulseInteractions.test j < 0.009 * old j + 0.025 * unit j + PulseInteractions.limit j := by
  obtain ⟨a,b⟩ := baseRange j hj far
  obtain ⟨_,c,d⟩ := inwardPart j hj far
  obtain ⟨p,q⟩ := abs_le.mp (PulseInteractions.combinedBound j)
  rw [actual j far]
  constructor <;> linarith only [a,b,c,d,p,q]

theorem remaining (j : CubicSite) (far : depth j+6 < 0) (ω : ℝ) :
    Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0 ↔
      -PulseOverlap.balance j 9 - boost j < PulseOverlap.remainder j := by
  rw [PulseInteractions.inward j far,actual j far]
  constructor <;> intro h <;> linarith only [h]

end LightDeflection.PulseGradient
