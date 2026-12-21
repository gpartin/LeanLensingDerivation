import LightDeflection.ReceiverPair
import LightDeflection.CycleSum
import LightDeflection.OccupiedLaunch
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming LeanMetric
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1500000

/-- Boundary term for depth Laplacian of the squared area. -/
def areaRim (f : ℤ → ℂ) (z : ℤ) :=
  (8*(Complex.normSq (f z) - Complex.normSq (f (z-1))) +
    (Complex.normSq (f z) - Complex.normSq (f (z-2))) +
    (Complex.normSq (f (z+1)) - Complex.normSq (f (z-1)))) / 722

def areaLinks (f : ℤ → ℂ) (z : ℤ) (g : ℂ) :=
  (8*(Complex.normSq (g-f (z-1)) + Complex.normSq (g-f (z+1))) +
      Complex.normSq (g-f (z-2)) + Complex.normSq (g-f (z+2))) / 722

theorem areaLinksPos (f : ℤ → ℂ) (z : ℤ) (g : ℂ) : 0 ≤ areaLinks f z g := by
  unfold areaLinks
  simp only [Complex.normSq_eq_norm_sq]
  positivity

theorem areaSquares (f : ℤ → ℂ) (z : ℤ) (g : ℂ) :
    dotR (depthLap f z) g / 361 =
      areaLinks f z g + (areaRim f z - areaRim f (z+1)) -
      9/361 * Complex.normSq (g-f z) := by
  unfold areaRim
  rw [show z+1-1=z by omega,show z+1-2=z-1 by omega,show z+1+1=z+2 by omega]
  simp [areaLinks,depthLap,dotR,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

def layerPair (a b : ℂ) := Complex.normSq a + Complex.normSq b

theorem chiSquare (a : ℝ) (u v : ℂ) :
    337/2 * Complex.normSq (v-u) + a * dotR u v / 2 =
      a/4 * layerPair u v + (337/2-a/4)*Complex.normSq (v-u) := by
  simp [layerPair,dotR,Complex.normSq_apply,Complex.mul_re]
  ring

theorem psiSquare (b : ℝ) (u v : ℂ) :
    Dynamic.kinetic u v + b * dotR u (star turnP * v) / 2 - phaseEnd turnP u v =
      (b/4 - 361/2*(1-turnP.re)) * layerPair u v +
      (361/2-b/4) * Complex.normSq (star turnP*v-u) := by
  have h : Complex.normSq (star turnP*v) = Complex.normSq v := by
    rw [Complex.normSq_mul,Complex.star_def,Complex.normSq_conj,norm_unit turnUnit,one_mul]
  have d (x y : ℂ) : Complex.normSq (x-y) =
      Complex.normSq x + Complex.normSq y - 2*dotR y x := by
    simp [dotR,Complex.normSq_apply,Complex.mul_re]
    ring
  rw [d,h,Dynamic.kinetic,d]
  simp [layerPair,phaseEnd,dotR,Complex.mul_re,Complex.mul_im]
  ring

theorem turnFloor : (4:ℝ)/5 < turnP.re := by
  obtain ⟨ua,ub,ar,ai,br,bi,_⟩ := reference_rotors
  obtain ⟨_,_,_,_,a,b,c,d⟩ := reference_data
  have e : 0.92 < alpha.re ∧ alpha.re < 0.93 := by
    change 0.92 < 1-(1/19:ℝ)^2*massA radius0 pop0/2 ∧
      1-(1/19:ℝ)^2*massA radius0 pop0/2 < 0.93
    constructor <;> linarith
  have f : 0.59 < beta.re ∧ beta.re < 0.60 := by
    change 0.59 < 1-(1/19:ℝ)^2*massB radius0 pop0/2 ∧
      1-(1/19:ℝ)^2*massB radius0 pop0/2 < 0.60
    constructor <;> linarith
  have u (z : ℂ) (hz : unit z) : z.re*z.re+z.im*z.im=1 := by
    simpa [Complex.mul_re] using congrArg Complex.re hz
  have g : 0.36 < alpha.im := by nlinarith only [e.2,ar,ai,u _ ua]
  have j : 0.79 < beta.im := by nlinarith only [f.2,br,bi,u _ ub]
  simp only [turnP,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  linarith only [mul_lt_mul f.1 e.1.le (by norm_num : (0:ℝ)<0.92) (by linarith : 0 ≤ beta.re),
    mul_lt_mul j g.le (by norm_num : (0:ℝ)<0.36) bi.le]

def weights (a b t : ℝ) :=
  min (min (a/4) (b/4 - 361/2*(1-turnP.re)))
    (min (337/2-a/4-9/361*t) (361/2-b/4-9/361*t))

theorem weightFloor {a b t : ℝ} (ha : 40 ≤ a) (ua : a ≤ 480)
    (hb : 200 ≤ b) (ub : b ≤ 480) (size : t ≤ b) :
    10 ≤ weights a b t := by
  simp only [weights,le_min_iff]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [ha,ua,hb,ub,size,turnFloor]

theorem ambientFloor :
    10 ≤ weights (massA radius0 pop0) (massB radius0 pop0) (χref^2+bath) := by
  obtain ⟨_,_,_,_,a,b,c,d⟩ := reference_data
  apply weightFloor <;> linarith only [a,b,c,d,LightDeflection.Dynamic.Flyby.Modes.base.2.2]


def liveMass (n k z : ℕ) := axialMass (axisC n k z) (axisP n k z)

theorem liveCap (n k z : ℕ) : liveMass n k z ≤ loadP n k z := by
  simp only [liveMass,axialMass,axisC,axisP,loadP,matterLoad,planeHistory,
    spread,Function.comp_apply,axisDepth,density,Fin.sum_univ_three]
  simp only [Complex.normSq_eq_norm_sq]
  linarith [sq_nonneg ‖(lineRun n k).chi z 0‖,sq_nonneg ‖(lineRun n k).chi z 1‖,
    sq_nonneg ‖(lineRun n k).psi z 0‖,sq_nonneg ‖(lineRun n k).psi z 1‖]

def savedWeight (n k z : ℕ) := weights (loadC n k z) (loadP n k z) (liveMass n k z)

theorem withinBand (n k z : ℕ)
    (a : 40 ≤ loadC n k z) (b : loadC n k z ≤ 480)
    (c : 200 ≤ loadP n k z) (d : loadP n k z ≤ 480) : 10 ≤ savedWeight n k z :=
  weightFloor a b c d (liveCap n k z)

def chiJump (n k z : ℕ) := transC n (k+1) z - transC n k z
def psiJump (n k z : ℕ) := star turnP * transP n (k+1) z - transP n k z
def twoLayerPower (n k z : ℕ) :=
  layerPair (transC n k z) (transC n (k+1) z) +
  layerPair (transP n k z) (transP n (k+1) z) +
  Complex.normSq (chiJump n k z) + Complex.normSq (psiJump n k z)

theorem mixedBound (n k z : ℕ) :
    Complex.normSq (carriedArea n k z - mixArea n k k z) ≤
      liveMass n k z * (Complex.normSq (chiJump n k z) + Complex.normSq (psiJump n k z)) := by
  rw [show carriedArea n k z - mixArea n k k z =
      crossPart (axisC n k z) (axisP n k z) (chiJump n k z) (psiJump n k z) by
        unfold carriedArea mixArea crossPart chiJump psiJump; ring,
    liveMass,← channelSquares]
  exact le_add_of_nonneg_left (Complex.normSq_nonneg _)

theorem advanceExpansion (n k z : ℕ) :
    advancePair n k z =
    loadC n k z * dotR (transC n k z) (transC n (k+1) z)/2 +
    loadP n k z * dotR (transP n k z) (star turnP * transP n (k+1) z)/2 +
    dotR (depthLap (mixArea n k k) z) (carriedArea n k z)/361 := by
  unfold advancePair stiffC stiffP carriedArea
  generalize depthLap (mixArea n k k) z = f
  generalize star turnP * transP n (k+1) z = y
  simp [dotR,Complex.mul_re,Complex.mul_im]
  ring

def storedLower (n k z : ℕ) :=
  savedWeight n k z * twoLayerPower n k z +
  areaLinks (mixArea n k k) z (carriedArea n k z)

theorem weightBound (a b t x y c p : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (hp : 0 ≤ p) :
    weights a b t * (x+y+c+p) ≤
    a/4*x + (b/4-361/2*(1-turnP.re))*y + (337/2-a/4)*c + (361/2-b/4)*p -
       9/361*(t*(c+p)) := by
  have u : (weights a b t ≤ a/4 ∧ weights a b t ≤ b/4-361/2*(1-turnP.re)) ∧
      (weights a b t ≤ 337/2-a/4-9/361*t ∧ weights a b t ≤ 361/2-b/4-9/361*t) :=
    by
      have h : weights a b t ≤ min (min (a/4) (b/4 - 361/2*(1-turnP.re)))
          (min (337/2-a/4-9/361*t) (361/2-b/4-9/361*t)) := le_rfl
      rwa [le_min_iff,le_min_iff,le_min_iff] at h
  linarith only [mul_le_mul_of_nonneg_right u.1.1 hx,mul_le_mul_of_nonneg_right u.1.2 hy,
    mul_le_mul_of_nonneg_right u.2.1 hc,mul_le_mul_of_nonneg_right u.2.2 hp]

theorem rowStored (n k z : ℕ) :
    storedLower n k z + (areaRim (mixArea n k k) z - areaRim (mixArea n k k) (z+1)) ≤
    jointEnergy (planeHistory n) k (axisCell z) + phaseSaved n k z := by
  apply le_trans _ (add_le_add (motionBound (planeHistory n) k (axisCell z)).2 le_rfl)
  have eq : motionRow (planeHistory n) k (axisCell z) =
      337/2 * Complex.normSq (chiJump n k z) + Dynamic.kinetic (transP n k z) (transP n (k+1) z) := by
    simp [motionRow,psiMotion,Carrier.amp,planeHistory,spread,axisDepth,chiJump,transC,valueAt,transP]
  rw [eq,phaseSaved,advanceExpansion,areaSquares]
  unfold storedLower savedWeight twoLayerPower
  have pos (u v : ℂ) : 0 ≤ layerPair u v :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have l := weightBound (loadC n k z) (loadP n k z) (liveMass n k z) _ _ _ _
    (pos (transC n k z) (transC n (k+1) z)) (pos (transP n k z) (transP n (k+1) z))
    (Complex.normSq_nonneg (chiJump n k z)) (Complex.normSq_nonneg (psiJump n k z))
  have m := mixedBound n k z
  unfold chiJump psiJump at l m ⊢
  linarith only [l,m,chiSquare (loadC n k z) (transC n k z) (transC n (k+1) z),
    psiSquare (loadP n k z) (transP n k z) (transP n (k+1) z)]


/-- Charge only the actual local shortfall in the four weights. -/
def storageDebt (n k z : ℕ) :=
  max 0 (massA radius0 pop0/4 - savedWeight n k z) * twoLayerPower n k z

theorem powerPos (n k z : ℕ) : 0 ≤ twoLayerPower n k z := by
  simp only [twoLayerPower,layerPair,Complex.normSq_eq_norm_sq]
  positivity

theorem referenceMinimum :
    weights (massA radius0 pop0) (massB radius0 pop0) (χref^2+bath) =
      massA radius0 pop0/4 := by
  obtain ⟨_,_,_,_,a,b,c,d⟩ := reference_data
  have e := LightDeflection.Dynamic.Flyby.Modes.base.2.2
  unfold weights
  rw [min_eq_left (by linarith only [b,c,turnFloor] :
    massA radius0 pop0/4 ≤ massB radius0 pop0/4-361/2*(1-turnP.re))]
  exact min_eq_left (le_min (by linarith) (by linarith))

/-- Regardless of how large the actual excursion is, its cost in the
endpoint lower bound is at most 11/40 times the larger load change. -/
def loadDistance (n k z : ℕ) :=
  max |loadC n k z - massA radius0 pop0| |loadP n k z - massB radius0 pop0|

theorem debtBound (n k z : ℕ) :
    storageDebt n k z ≤ 11/40 * loadDistance n k z * twoLayerPower n k z := by
  have ca : |loadC n k z - massA radius0 pop0| ≤ loadDistance n k z := le_max_left _ _
  have pa : |loadP n k z - massB radius0 pop0| ≤ loadDistance n k z := le_max_right _ _
  have hn := (abs_nonneg _).trans ca
  obtain ⟨e,f⟩ := abs_le.mp ca
  obtain ⟨g,h⟩ := abs_le.mp pa
  have t := liveCap n k z
  have l := referenceMinimum.ge
  simp only [weights,le_min_iff] at l
  have v : massA radius0 pop0/4 - 11/40*loadDistance n k z ≤ savedWeight n k z := by
    simp only [savedWeight,weights,le_min_iff]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [e,f,g,h,t,hn,l.1.2,l.2.1,l.2.2,
      LightDeflection.Dynamic.Flyby.Modes.base.2.2]
  apply mul_le_mul_of_nonneg_right _ (powerPos n k z)
  exact max_le (by linarith only [hn]) (by linarith only [v])

def terminalSum (n z N : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ j ∈ Finset.range (extent N z), f n N (z+j)

theorem terminalBound (n z N : ℕ) (hn : 0 < n) :
    terminalSum n z N storedLower + areaRim (mixArea n N N) z ≤
      outerHold n z N + phaseRow n z N N := by
  let f := fun j : ℕ => areaRim (mixArea n N N) ((z+j:ℕ):ℤ)
  have e (j : ℕ) : storedLower n N (z+j) + (f j - f (j+1)) ≤
      jointEnergy (planeHistory n) N (axisCell (z+j)) + phaseSaved n N (z+j) := by
    rw [show f (j+1) = areaRim (mixArea n N N) (((z+j:ℕ):ℤ)+1) by
      unfold f; congr 1]
    exact rowStored n N (z+j)
  have out : f (extent N z) = 0 := by
    let i := ((z+extent N z:ℕ):ℤ)
    have g : 2*(N:ℤ)+2 < i := by unfold i extent; omega
    have quiet := mixQuiet n N hn
    change areaRim _ i = 0
    simp [areaRim,quiet i (by omega),quiet (i-1) (by omega),
      quiet (i-2) (by omega),quiet (i+1) (by omega)]
  have a := Finset.sum_le_sum (s:=Finset.range (extent N z)) (fun j _ => e j)
  rw [Finset.sum_add_distrib,Finset.sum_range_sub',out,sub_zero,Finset.sum_add_distrib] at a
  exact a

def cutExpense (n : ℕ) (ε : ℝ) :=
  max (penalty n (2*n) ε + transferLoss n) (penalty n (4*n) ε)

def unsettled (n z N : ℕ) :=
  (∑ k ∈ Finset.range N, phasePass n k z) + integralOn residualWork n z N -
    areaRim (mixArea n N N) z

theorem surplusLower (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) :
    terminalSum n (4*n) (76*n) storedLower - unsettled n (4*n) (76*n) - cutExpense n ε ≤
      excessStore n ε := by
  have a := terminalBound n (4*n) (76*n) (by omega)
  have b := phaseFormula n (4*n) (76*n) (by omega) (by omega)
  rw [trimWork _ _ _ (by omega),phaseReturn] at b
  unfold excessStore pairLoad unsettled cutExpense
  linarith only [a,b]


/-- The original field values remain in every term. This bound charges
departure from the populated reference only where the pulse is present. -/
def exposure (n k z : ℕ) := loadDistance n k z * twoLayerPower n k z

theorem referenceCredit (n k z : ℕ) :
    (55/4) * twoLayerPower n k z - (11/40) * exposure n k z ≤ storedLower n k z := by
  have a := powerPos n k z
  have b := reference_data.2.2.2.2.1
  have c := debtBound n k z
  have h := mul_le_mul_of_nonneg_right
    (le_max_right (0:ℝ) (massA radius0 pop0/4 - savedWeight n k z)) a
  unfold storageDebt at c
  unfold storedLower exposure
  linarith only [h,c,mul_le_mul_of_nonneg_right b.le a,
    areaLinksPos (mixArea n k k) z (carriedArea n k z)]

theorem integratedCredit (n z N : ℕ) :
    55/4 * terminalSum n z N twoLayerPower - 11/40 * terminalSum n z N exposure ≤
      terminalSum n z N storedLower := by
  unfold terminalSum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ => referenceCredit n N (z+j)

def credited (n : ℕ) (ε : ℝ) :=
  55/4 * terminalSum n (4*n) (76*n) twoLayerPower -
  11/40 * terminalSum n (4*n) (76*n) exposure -
  unsettled n (4*n) (76*n) - cutExpense n ε

theorem bothReceivers (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) :
    credited n ε ≤ excessStore n ε ∧
    worstCost n ε + credited n ε ≤ available n (76*n) := by
  have a : credited n ε ≤ excessStore n ε :=
    (sub_le_sub (sub_le_sub (integratedCredit n (4*n) (76*n)) le_rfl) le_rfl).trans
      (surplusLower n hn ε)
  refine ⟨a,?_⟩
  unfold excessStore at a
  linarith only [a,sharedStore n hn ε]

/-- Conditional consequence for intensity and flow alone. The timing
hypotheses are independent of this estimate. -/
theorem storagePassage {ε : ℝ} (e : 0 < ε)
    (h : sustained (fun n => credited n ε)) :
    sustained (fun n => afterAt 76 n n) ∧ sustained (fun n => afterAt 76 n (2*n)) ∧
    (∀ᶠ n in atTop, passes 76 n (2*n) ∧ passes 76 n (4*n)) := by
  obtain ⟨d,hd,g⟩ := h
  have b : sustained (fun n => excessStore n ε) := by
    refine ⟨d,hd,?_⟩
    filter_upwards [g,eventually_ge_atTop 2] with n l hn
    exact l.trans (bothReceivers n hn ε).1
  obtain ⟨c,hc,m⟩ := (uniformGap ε).mpr b
  have f : ∀ᶠ n in atTop, forwardBound n n ε ∧ forwardBound n (2*n) ε := by
    filter_upwards [m,availableLimit.eventually_const_lt hc,eventually_ge_atTop 2] with n a u hn
    unfold worstCost at a
    obtain ⟨l,r⟩ := max_lt_iff.mp (a.trans_lt u)
    rw [show 4*n = 2*(2*n) by omega] at r
    exact ⟨costBound n n hn le_rfl ε l,costBound n _ hn (by omega) ε r⟩
  obtain ⟨a,p⟩ := oneReceiver (fun n => n) (by intro n; omega) e (f.mono fun _ j => j.1)
  obtain ⟨b',q⟩ := oneReceiver (fun n => 2*n) (by intro n; omega) e (f.mono fun _ j => j.2)
  refine ⟨a,b',?_⟩
  filter_upwards [p,q] with n l r
  rw [show 2*(n:ℤ) = ((2*n:ℕ):ℤ) by omega,show 4*(n:ℤ) = ((2*(2*n):ℕ):ℤ) by omega]
  exact ⟨l,r⟩

end LightDeflection.Receiver
