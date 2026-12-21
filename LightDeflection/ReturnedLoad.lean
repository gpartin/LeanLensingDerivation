import LightDeflection.StoredPulse
import LightDeflection.LoadCancellation
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming LeanMetric
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

/-- Reversible transverse part of the on-site load. -/
def selfAt (n k z : ℕ) := selfPotential (planeHistory n k) (axisCell z)
def exchangeAt (n k z : ℕ) :=
  crossLoad (planeHistory n k) (planeHistory n (k+1)) (axisCell z)
def jumpAt (n k z : ℕ) :=
  ((loadC n (k+1) z - loadC n k z)*Complex.normSq (chiJump n k z) +
   (loadP n (k+1) z - loadP n k z)*Complex.normSq (psiJump n k z))/4

def chiSlipForce (n k z : ℕ) :=
  ((2/361:ℝ):ℂ)*(star (slipP n k z)*depthLap (mixArea n (k+1) (k+1)) z +
    star (axisP n k z)*star beta*depthLap (slipArea n k) z)
def psiSlipForce (n k z : ℕ) :=
  ((2/361:ℝ):ℂ)*(star (slipC n k z)*depthLap (mixArea n (k+1) (k+1)) z +
    star (axisC n k z)*star alpha*depthLap (slipArea n k) z)
def linkAt (n k z : ℕ) :=
  (dotR (chiSlipForce n k z) (transC n k z) -
   dotR (psiSlipForce n k z) (turnP*transP n k z))/2
def signedAt (n k z : ℕ) := exchangeAt n k z - jumpAt n k z + linkAt n k z

theorem selfValue (n k z : ℕ) :
    selfAt n k z = (2*Complex.normSq (transP n k z)*Complex.normSq (transC n k z) +
      (Complex.normSq (transP n k z))^2)/4 := by
  simp [selfAt,selfPotential,pPower,cPower,planeHistory,spread,axisDepth,transC,transP,valueAt]

theorem rotateStep (u v : ℂ) :
    2 * (dotR v (turnP*u) - dotR u v) =
      Complex.normSq (v-u) - Complex.normSq (star turnP*v-u) := by
  have h : Complex.normSq (star turnP*v) = Complex.normSq v := by
    rw [Complex.normSq_mul,Complex.star_def,Complex.normSq_conj,norm_unit turnUnit,one_mul]
  have d (x y : ℂ) : Complex.normSq (x-y) =
      Complex.normSq x + Complex.normSq y - 2*dotR y x := by
    simp [dotR,Complex.normSq_apply,Complex.mul_re]
    ring
  rw [d,d,h]
  simp [dotR,Complex.mul_re,Complex.mul_im]
  ring

/-- Import the old unrotated load identity, then adjust only the Ψ jump. -/
theorem rotatedLoad (n k z : ℕ) :
    (loadC n (k+1) z - loadC n k z) * dotR (transC n k z) (transC n (k+1) z)/2 +
    (loadP n (k+1) z - loadP n k z) * dotR (transP n (k+1) z) (turnP*transP n k z)/2 =
    selfAt n (k+1) z - selfAt n k z + exchangeAt n k z - jumpAt n k z := by
  have l := Dynamic.loadSplit (planeHistory n k) (planeHistory n (k+1)) (axisCell z)
  unfold pump Dynamic.remaining areaPart at l
  have h := add_right_cancel (l.trans (add_assoc _ _ _).symm)
  have c (j : ℕ) : (planeHistory n j).chi (axisCell z) 0 = transC n j z := by
    simp [planeHistory,spread,axisDepth,transC,valueAt]
  have p (j : ℕ) : (planeHistory n j).psi (axisCell z) 0 = transP n j z := by
    simp [planeHistory,spread,axisDepth,transP]
  simp only [stepLoad,c,p,show ∀ j, chiLoad (planeHistory n j) (axisCell z) = loadC n j z
    from fun _ => rfl, show ∀ j, psiLoad (planeHistory n j) (axisCell z) = loadP n j z
    from fun _ => rfl] at h
  unfold selfAt exchangeAt jumpAt chiJump psiJump
  linear_combination h + (loadP n (k+1) z - loadP n k z)/4 * rotateStep (transP n k z) (transP n (k+1) z)

theorem returnedStep (n k z : ℕ) :
    residualWork n k z = selfAt n (k+1) z - selfAt n k z + signedAt n k z := by
  have c (a : ℝ) (u v w : ℂ) :
      dotR ((a:ℂ)*u+w) v = a * dotR v u + dotR w v := by
    simp [dotR,Complex.mul_re,Complex.mul_im]; ring
  have p (a : ℝ) (u v w : ℂ) :
      dotR ((a:ℂ)*u-w) v = a * dotR u v - dotR w v := by
    simp [dotR,Complex.mul_re,Complex.mul_im]; ring
  rw [residualWork,factorC,factorP,c,p,signedAt,linkAt,chiSlipForce,psiSlipForce]
  linarith only [rotatedLoad n k z]

theorem returnedSum (n z N : ℕ) (hn : 0 < n) (hz : 2 ≤ z) :
    integralOn residualWork n z N = terminalSum n z N selfAt + integralOn signedAt n z N := by
  have first : (∑ j ∈ Finset.range (extent N z), selfAt n 0 (z+j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have a := notYet n 1 0 hn (by omega) (by omega) (z+j : ℕ) (by omega)
    rw [selfValue,a.2]; simp
  rw [rowForm,rowForm]
  simp_rw [returnedStep]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib,Finset.sum_range_sub (fun k => ∑ j ∈ Finset.range (extent N z), selfAt n k (z+j)),first,sub_zero]
  rfl


/-- Remove the current transverse densities from the amplitude weights.
The next layer retains its positive mixed term. -/
def lowC (n k z : ℕ) := loadC n k z - Complex.normSq (transP n k z)
def lowP (n k z : ℕ) := loadP n k z - Complex.normSq (transC n k z) -
  Complex.normSq (transP n k z)
def nextShare (n k z : ℕ) :=
  (Complex.normSq (transP n k z)*Complex.normSq (transC n (k+1) z) +
  (Complex.normSq (transC n k z)+Complex.normSq (transP n k z))*
    Complex.normSq (transP n (k+1) z))/4

theorem nextSharePos (n k z : ℕ) : 0 ≤ nextShare n k z := by
  simp only [nextShare,Complex.normSq_eq_norm_sq]
  positivity

def freeWeight (n k z : ℕ) :=
  min (min (lowC n k z/4) (lowP n k z/4 - 361/2*(1-turnP.re)))
    (min (337/2-loadC n k z/4-9/361*liveMass n k z)
      (361/2-loadP n k z/4-9/361*liveMass n k z))

theorem freeFloor (n k z : ℕ)
    (hc : 40 ≤ lowC n k z) (hp : 200 ≤ lowP n k z)
    (uc : loadC n k z ≤ 480) (up : loadP n k z ≤ 480) : 10 ≤ freeWeight n k z := by
  simp only [freeWeight,le_min_iff]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hc,hp,uc,up,liveCap n k z,turnFloor]

def freeStore (n k z : ℕ) :=
  freeWeight n k z * twoLayerPower n k z + nextShare n k z +
    areaLinks (mixArea n k k) z (carriedArea n k z)

theorem freeRow (n k z : ℕ) :
    freeStore n k z + selfAt n k z + (areaRim (mixArea n k k) z - areaRim (mixArea n k k) (z+1)) ≤
    jointEnergy (planeHistory n) k (axisCell z) + phaseSaved n k z := by
  apply le_trans _ (add_le_add (motionBound (planeHistory n) k (axisCell z)).2 le_rfl)
  have eq : motionRow (planeHistory n) k (axisCell z) =
      337/2 * Complex.normSq (chiJump n k z) + Dynamic.kinetic (transP n k z) (transP n (k+1) z) := by
    simp [motionRow,psiMotion,Carrier.amp,planeHistory,spread,axisDepth,chiJump,transC,valueAt,transP]
  rw [eq,phaseSaved,advanceExpansion,areaSquares,selfValue]
  have b : freeWeight n k z ≤ freeWeight n k z := le_rfl
  conv_rhs at b => unfold freeWeight
  simp only [le_min_iff] at b
  have pos (u v : ℂ) : 0 ≤ layerPair u v :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have l := mul_le_mul_of_nonneg_right b.1.1 (pos (transC n k z) (transC n (k+1) z))
  have r := mul_le_mul_of_nonneg_right b.1.2 (pos (transP n k z) (transP n (k+1) z))
  have u := mul_le_mul_of_nonneg_right b.2.1 (Complex.normSq_nonneg (chiJump n k z))
  have v := mul_le_mul_of_nonneg_right b.2.2 (Complex.normSq_nonneg (psiJump n k z))
  have m := mixedBound n k z
  have c := chiSquare (loadC n k z) (transC n k z) (transC n (k+1) z)
  have p := psiSquare (loadP n k z) (transP n k z) (transP n (k+1) z)
  simp only [freeStore,nextShare,twoLayerPower,lowC,lowP,layerPair,chiJump,psiJump]
    at l r u v m c p ⊢
  linarith only [l,r,u,v,m,c,p]

theorem freeTerminal (n z N : ℕ) (hn : 0 < n) :
    terminalSum n z N freeStore + terminalSum n z N selfAt + areaRim (mixArea n N N) z ≤
      outerHold n z N + phaseRow n z N N := by
  let f := fun j : ℕ => areaRim (mixArea n N N) ((z+j:ℕ):ℤ)
  have e (j : ℕ) : freeStore n N (z+j) + selfAt n N (z+j) + (f j - f (j+1)) ≤
      jointEnergy (planeHistory n) N (axisCell (z+j)) + phaseSaved n N (z+j) := by
    rw [show f (j+1) = areaRim (mixArea n N N) (((z+j:ℕ):ℤ)+1) by
      unfold f; congr 1]
    exact freeRow n N (z+j)
  have out : f (extent N z) = 0 := by
    let i := ((z+extent N z:ℕ):ℤ)
    have g : 2*(N:ℤ)+2 < i := by unfold i extent; omega
    have quiet := mixQuiet n N hn
    change areaRim _ i = 0
    simp [areaRim,quiet i (by omega),quiet (i-1) (by omega),
      quiet (i-2) (by omega),quiet (i+1) (by omega)]
  have a := Finset.sum_le_sum (s:=Finset.range (extent N z)) (fun j _ => e j)
  rw [Finset.sum_add_distrib,Finset.sum_range_sub',out,sub_zero,Finset.sum_add_distrib] at a
  rw [Finset.sum_add_distrib] at a
  exact a

def unreturnedCost (n : ℕ) (ε : ℝ) :=
  (∑ k ∈ Finset.range (76*n), phasePass n k (4*n:ℕ)) +
    integralOn signedAt n (4*n) (76*n) -
    areaRim (mixArea n (76*n) (76*n)) (4*n:ℕ) + cutExpense n ε

def freeMargin (n : ℕ) (ε : ℝ) :=
  terminalSum n (4*n) (76*n) freeStore - unreturnedCost n ε

theorem freeReceivers (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) :
    freeMargin n ε ≤ excessStore n ε ∧
    worstCost n ε + freeMargin n ε ≤ available n (76*n) := by
  have a := freeTerminal n (4*n) (76*n) (by omega)
  have b := phaseFormula n (4*n) (76*n) (by omega) (by omega)
  rw [trimWork _ _ _ (by omega),phaseReturn,returnedSum n (4*n) (76*n) (by omega) (by omega)] at b
  have c : freeMargin n ε ≤ excessStore n ε := by
    unfold freeMargin unreturnedCost excessStore pairLoad cutExpense
    linarith only [a,b]
  refine ⟨c,?_⟩
  unfold excessStore at c
  linarith only [c,sharedStore n hn ε]

/-- A small weight costs only the local shortfall. No global band assumption. -/
def freeDebt (n k z : ℕ) := max 0 (10 - freeWeight n k z) * twoLayerPower n k z

theorem noDebt (n k z : ℕ)
    (hc : 40 ≤ lowC n k z) (hp : 200 ≤ lowP n k z)
    (uc : loadC n k z ≤ 480) (up : loadP n k z ≤ 480) : freeDebt n k z = 0 := by
  rw [freeDebt,max_eq_left (sub_nonpos.mpr (freeFloor n k z hc hp uc up)),zero_mul]

theorem freePower (n z N : ℕ) :
    10 * terminalSum n z N twoLayerPower - terminalSum n z N freeDebt ≤
      terminalSum n z N freeStore := by
  unfold terminalSum
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (10 - freeWeight n N (z+j)))
    (powerPos n N (z+j))
  unfold freeDebt freeStore
  linarith only [h,nextSharePos n N (z+j),areaLinksPos (mixArea n N N) (z+j:ℕ) (carriedArea n N (z+j:ℕ))]


/-- Uniform survival after subtracting signed work and local shortfalls. -/
theorem freePassage {ε : ℝ} (e : 0 < ε)
    (h : sustained (fun n => 10 * terminalSum n (4*n) (76*n) twoLayerPower -
      terminalSum n (4*n) (76*n) freeDebt - unreturnedCost n ε)) :
    sustained (fun n => afterAt 76 n n) ∧ sustained (fun n => afterAt 76 n (2*n)) ∧
    (∀ᶠ n in atTop, passes 76 n (2*n) ∧ passes 76 n (4*n)) := by
  obtain ⟨d,hd,g⟩ := h
  have b : sustained (fun n => excessStore n ε) := by
    refine ⟨d,hd,?_⟩
    filter_upwards [g,eventually_ge_atTop 2] with n l hn
    exact l.trans ((sub_le_sub (freePower n (4*n) (76*n)) le_rfl).trans
      (freeReceivers n hn ε).1)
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


/-- Normalize the part passing through the site by the actual neighbor
drive. This removes the arbitrary intensity target from the existence test. -/
def driveSize (n z : ℕ) := Real.sqrt ((n:ℝ)*driveSq n z)
def stationFloor (n z : ℕ) :=
  min (netCut n (76*n) z) (throughSite n z / (1 + driveSize n z))
def jointFloor (n : ℕ) := min (stationFloor n (2*n)) (stationFloor n (4*n))

theorem driveScale (n z : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt ((n:ℝ)*r^2*driveSq n z) = r * driveSize n z := by
  rw [show (n:ℝ)*r^2*driveSq n z = r^2*((n:ℝ)*driveSq n z) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr,driveSize]

theorem costMargin (n z : ℕ) (hz : 3 ≤ z) (d : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    passageCost n z (r^2) + d ≤ available n (76*n) ↔
    d ≤ netCut n (76*n) z ∧ d + r * driveSize n z ≤ throughSite n z := by
  have h : netCut n (76*n) z + Receiver.retained n z - supplied n z =
    available n (76*n) := exactBudget n _ _ hz
  rw [passageCost,driveScale n z hr,throughSite,← h,← le_sub_iff_add_le,
      ← le_sub_iff_add_le',max_le_iff]
  constructor <;> intro a <;> constructor <;> linarith only [a.1,a.2]

theorem calibratedFloor (n z : ℕ) (hz : 3 ≤ z) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ stationFloor n z ↔ passageCost n z (r^2) + r ≤ available n (76*n) := by
  have hd : 0 ≤ driveSize n z := Real.sqrt_nonneg _
  rw [stationFloor,le_min_iff,le_div_iff₀ (by linarith : 0 < 1 + driveSize n z),
    costMargin n z hz r hr,mul_add,mul_one]

theorem jointTest (n : ℕ) (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ jointFloor n ↔ r ≤ excessStore n (r^2) := by
  rw [jointFloor,le_min_iff,calibratedFloor n _ (by omega) hr,
    calibratedFloor n _ (by omega) hr,← max_le_iff,max_add_add_right]
  change worstCost n (r^2) + r ≤ available n (76*n) ↔ _
  rw [sharedStore n hn,excessStore]
  constructor <;> intro a <;> linarith only [a]

theorem uniformTest :
    (∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, c < 10 ∧ ∀ᶠ n in atTop, worstCost n ε ≤ c) ↔
    sustained jointFloor := by
  constructor
  · rintro ⟨ε,e,h⟩
    obtain ⟨d,hd,b⟩ := (uniformGap ε).mp h
    let r := min d (Real.sqrt ε)
    have hr : 0 < r := lt_min hd (Real.sqrt_pos.2 e)
    refine ⟨r,hr,?_⟩
    filter_upwards [b,eventually_ge_atTop 2] with n l hn
    have a : worstCost n ε + d ≤ available n (76*n) := by
      rw [sharedStore n hn]
      change d ≤ excessStore n ε at l
      unfold excessStore at l
      linarith only [l]
    have step (z : ℕ) (hz : 3 ≤ z) (s : passageCost n z ε ≤ worstCost n ε) :
        r ≤ stationFloor n z := by
      have f := (add_le_add s (le_refl d)).trans a
      rw [← Real.sq_sqrt e.le] at f
      obtain ⟨x,y⟩ := (costMargin n z hz d (Real.sqrt_nonneg ε)).mp f
      rw [calibratedFloor n z hz hr.le,costMargin n z hz r hr.le]
      exact ⟨(min_le_left ..).trans x,(add_le_add (min_le_left ..)
        (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _))).trans y⟩
    exact le_min (step _ (by omega) (le_max_left ..)) (step _ (by omega) (le_max_right ..))
  · rintro ⟨r,hr,b⟩
    refine ⟨r^2,by positivity,(uniformGap _).mpr ⟨r,hr,?_⟩⟩
    filter_upwards [b,eventually_ge_atTop 2] with n h hn
    exact (jointTest n hn hr.le).mp h

/-- At either receiver a bounded direct contribution forces the squared
neighbor drive to scale at most as the inverse refinement. -/
theorem necessaryScale (n z : ℕ) {r M : ℝ} (hr : 0 < r)
    (h : r ≤ stationFloor n z) (b : throughSite n z ≤ M) :
    (n:ℝ) * driveSq n z ≤ (M/r - 1)^2 := by
  have hd : 0 ≤ driveSize n z := Real.sqrt_nonneg _
  have l := (le_div_iff₀ (by linarith : 0 < 1 + driveSize n z)).mp
    (le_min_iff.mp h).2
  have u : driveSize n z ≤ M/r - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hr]
    linarith only [l,b]
  have g : 0 ≤ driveSq n z := by
    unfold driveSq changeSum
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have p := pow_le_pow_left₀ hd u 2
  rw [driveSize,Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) g)] at p
  exact p

theorem scaleAtBoth (h : sustained jointFloor) {M : ℝ}
    (b : ∀ᶠ n in atTop, throughSite n (2*n) ≤ M ∧ throughSite n (4*n) ≤ M) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (n:ℝ)*driveSq n (2*n) ≤ C ∧ (n:ℝ)*driveSq n (4*n) ≤ C := by
  obtain ⟨r,hr,a⟩ := h
  refine ⟨(M/r - 1)^2,?_⟩
  filter_upwards [b,a] with n m f
  obtain ⟨u,v⟩ := le_min_iff.mp f
  exact ⟨necessaryScale n _ hr u m.1,necessaryScale n _ hr v m.2⟩

/-- With controlled drive, the zero-target margin already suffices.
Here r is selected by the estimates, never inserted into the evolution. -/
theorem fromZeroCost {C : ℝ}
    (b : ∀ᶠ n : ℕ in atTop, (n:ℝ)*driveSq n (2*n) ≤ C ∧ (n:ℝ)*driveSq n (4*n) ≤ C)
    (h : sustained (fun n => excessStore n 0)) : sustained jointFloor := by
  obtain ⟨d,hd,a⟩ := h
  let r := d / (1 + Real.sqrt C)
  have hr : 0 < r := by unfold r; positivity
  have eq : r * (1 + Real.sqrt C) = d := div_mul_cancel₀ d (by positivity)
  refine ⟨r,hr,?_⟩
  filter_upwards [b,a,eventually_ge_atTop 2] with n m f hn
  have l : worstCost n 0 + d ≤ available n (76*n) := by
    rw [sharedStore n hn]
    change d ≤ excessStore n 0 at f
    unfold excessStore at f
    linarith only [f]
  have step (z : ℕ) (hz : 3 ≤ z) (s : passageCost n z 0 ≤ worstCost n 0)
      (g : (n:ℝ)*driveSq n z ≤ C) : r ≤ stationFloor n z := by
    have q : passageCost n z ((0:ℝ)^2) + d ≤ available n (76*n) := by
      rw [zero_pow (by decide : 2 ≠ 0)]
      exact (add_le_add s le_rfl).trans l
    obtain ⟨x,y⟩ := (costMargin n z hz d le_rfl).mp q
    have u : r * (1 + driveSize n z) ≤ d :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt g)) hr.le).trans eq.le
    have v : 0 ≤ driveSize n z := Real.sqrt_nonneg _
    rw [stationFloor,le_min_iff,le_div_iff₀ (by linarith : 0 < 1 + driveSize n z)]
    exact ⟨by nlinarith only [x,u,mul_nonneg hr.le v],by linarith only [u,y]⟩
  exact le_min (step _ (by omega) (le_max_left ..) m.1) (step _ (by omega) (le_max_right ..) m.2)

/-- Exact remaining test in the bounded direct-flow regime. -/
theorem boundedCriterion {M : ℝ}
    (b : ∀ᶠ n in atTop, throughSite n (2*n) ≤ M ∧ throughSite n (4*n) ≤ M) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, c < 10 ∧ ∀ᶠ n in atTop, worstCost n ε ≤ c) ↔
    sustained (fun n => excessStore n 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)*driveSq n (2*n) ≤ C ∧ (n:ℝ)*driveSq n (4*n) ≤ C := by
  rw [uniformTest]
  constructor
  · intro h
    obtain ⟨C,g⟩ := scaleAtBoth h b
    obtain ⟨r,hr,a⟩ := h
    refine ⟨⟨r,hr,?_⟩,max 0 C,le_max_left ..,?_⟩
    · filter_upwards [a,eventually_ge_atTop 2] with n f hn
      have step (z : ℕ) (hz : 3 ≤ z) (s : r ≤ stationFloor n z) :
          passageCost n z 0 + r ≤ available n (76*n) := by
        have h := (calibratedFloor n z hz hr.le).mp s
        obtain ⟨u,v⟩ := (costMargin n z hz r hr.le).mp h
        have e := mul_nonneg hr.le (show 0 ≤ driveSize n z from Real.sqrt_nonneg _)
        have l := (costMargin n z hz r (le_refl (0:ℝ))).mpr
          ⟨u,by linarith only [v,e]⟩
        simpa only [zero_pow (by decide : 2 ≠ 0)] using l
      obtain ⟨x,y⟩ := le_min_iff.mp f
      have l : worstCost n 0 + r ≤ available n (76*n) := by
        rw [worstCost,← max_add_add_right,max_le_iff]
        exact ⟨step _ (by omega) x,step _ (by omega) y⟩
      rw [sharedStore n hn] at l
      change r ≤ excessStore n 0
      unfold excessStore
      linarith only [l]
    · exact g.mono fun _ j => ⟨j.1.trans (le_max_right ..),j.2.trans (le_max_right ..)⟩
  · rintro ⟨h,C,_,g⟩
    exact fromZeroCost g h

end LightDeflection.Receiver
