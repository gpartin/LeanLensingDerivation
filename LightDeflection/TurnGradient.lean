import LightDeflection.PulseArm
noncomputable section
namespace LightDeflection.TurnGradient
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic
open LightDeflection.Joint (Sample)
open LightDeflection.PulseDistance
open LightDeflection.Dynamic.Flyby.Modes (setup)
open LightDeflection.PulseArm
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 850000

/-- Subtract an affine transverse field without changing the C19 equation. -/
theorem linear (b : ℤ) (x : CubicSite) :
    (∑ d, normalizedWeight d * (gap b x - gap b (nb x d))) = 0 := by
  simp only [gap,lateralStep,Int.cast_add]
  norm_num [C19Neighbor,Fin.sum_univ_succ,normalizedWeight,c19Weight,skew,c19Coord]

def wall (i : CubicSite) (b : ℤ) (L : ℝ) (x : CubicSite) :=
  latticeRadius (x-i)^2 + 2 + 2 * gap b x * (5*L-gap b x)

theorem wallLaw (i : CubicSite) (b : ℤ) (L : ℝ) (x : CubicSite) :
    (∑ d, normalizedWeight d * (wall i b L x - wall i b L (nb x d))) = 2 := by
  have k := congrArg (fun a => 2*(5*L-radius i)*a) (linear b x)
  rw [mul_zero] at k
  conv_rhs => rw [← shieldLaw i b x, ← add_zero (∑ d, _), ← k]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by unfold wall shield;ring

/-- Two-sided interior control. The slope k is arbitrary. Only the
    annulus is tested. The middle can be one lattice label from the mirror. -/
theorem interior {i : CubicSite} {b : ℤ} (hb : 0 < b) (hi : lateral i < b)
    {L A k : ℝ} (big : 2 ≤ L) (small : 16*L ≤ radius i) (ap : 0 < A)
    (rim : ∀ x, lateral x < b → L ≤ latticeRadius (x-i) → latticeRadius (x-i) ≤ 2*L →
      |greenDiff b x - k * gap b x| ≤ A * wall i b L x) :
    |greenDiff b i - k * gap b i| ≤ A * wall i b L i := by
  let S := {x : CubicSite | lateral x < b ∧ latticeRadius (x-i) < L}
  have fin : S.Finite := (PulseArm.finite i b).subset (fun x h => ⟨h.1,by linarith [h.2]⟩)
  have z : latticeRadius (i-i)^2 = 0 := by simp [normSq]
  have ini : i ∈ S := ⟨hi, by nlinarith⟩
  suffices both : ∀ u : ℝ, |u| ≤ 1 →
      u * (greenDiff b i - k * gap b i) ≤ A * wall i b L i by
    exact abs_le.mpr ⟨by linarith [both (-1) (by norm_num)],by simpa using both 1 (by norm_num)⟩
  intro u hu
  let f := fun x => u * (greenDiff b x - k * gap b x) - A * wall i b L x
  obtain ⟨x,hx,top⟩ := fin.toFinset.exists_max_image f ⟨i,fin.mem_toFinset.mpr ini⟩
  obtain ⟨leftx,close⟩ := fin.mem_toFinset.mp hx
  by_contra! fail
  have pos : 0 < f x := lt_of_lt_of_le (sub_pos.mpr fail) (top i (fin.mem_toFinset.mpr ini))
  have nz : x ≠ 0 := by
    intro eq
    subst x
    have q : latticeRadius ((0:CubicSite)-i)^2 = latticeRadius i^2 := by simp [normSq]
    unfold radius at small
    nlinarith only [q,close,small,big,lattice_radius_nonnegative ((0:CubicSite)-i)]
  have localMax (d : C19Neighbor) : f (nb x d) ≤ f x := by
    have r := lattice_radius_sub_add (nb x d - i) (x-i)
    rw [show nb x d - i - (x-i) = nb x d - x by abel] at r
    have nearD : latticeRadius (nb x d-i) ≤ 2*L := by linarith only [r,close,move x d,big]
    rcases lt_trichotomy (lateral (nb x d)) b with l|l|l
    · by_cases v : latticeRadius (nb x d-i) < L
      · exact top _ (fin.mem_toFinset.mpr ⟨l,v⟩)
      · apply le_trans _ pos.le
        apply sub_nonpos.mpr
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (rim _ l (le_of_not_gt v) nearD)
    · have w : 0 ≤ wall i b L (nb x d) := by
        rw [wall,gap,l];simp; positivity
      apply le_trans _ pos.le
      unfold f
      rw [greenDiff,fixedMirror l,sub_self,gap,l,sub_self,mul_zero,sub_zero,mul_zero]
      exact sub_nonpos.mpr (mul_nonneg ap.le w)
    · obtain ⟨q,v,w⟩ := crossing leftx l
      have n : 0 ≤ wall i b L x + wall i b L (nb x d) := by
        rw [wall,wall,v,w]
        linarith only [sq_nonneg (latticeRadius (x-i)),sq_nonneg (latticeRadius (nb x d-i))]
      have y : greenDiff b (nb x d) = -greenDiff b x := by rw [q,greenDiff,greenDiff,twice];ring
      unfold f at pos ⊢
      rw [y,w,v]
      rw [v] at pos
      linarith only [pos,mul_nonneg ap.le n]
  have nonneg : 0 ≤ ∑ d, normalizedWeight d * (f x - f (nb x d)) :=
    Finset.sum_nonneg fun d _ => mul_nonneg
      (by unfold normalizedWeight c19Weight; split <;> norm_num) (sub_nonneg.mpr (localMax d))
  have lap : (∑ d, normalizedWeight d * (greenDiff b x - greenDiff b (nb x d))) = 0 := by
    have e := greenEquation hb x leftx
    rw [ite_eq_right nz] at e
    exact e
  have eq : (∑ d, normalizedWeight d * (f x - f (nb x d))) = u * (0 - k * 0) - A * 2 := by
    conv_rhs =>
      lhs; rhs
      lhs; rw [← lap]
    conv_rhs => lhs; rhs; rhs; rhs; rw [← linear b x]
    rw [← wallLaw i b L x,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by unfold f;ring
  linarith only [nonneg,eq,ap]

/-- Factor the leading inverse-distance contrast before taking limits.
    This avoids dividing a small error by the thickness of the beam. -/
def shape (z : ℝ × ℝ × ℝ) :=
  2*scale / ((z.1 + z.2.2)*(z.2.1 + z.2.2)*(z.1+z.2.1))

def args (R : ℝ) (b : ℤ) (x : CubicSite) :=
  (latticeRadius x/R, latticeRadius (mirror b x)/R, 1/R)

theorem shapeLaw {R : ℝ} (r : 0 < R) {b : ℤ} (hb : 0 < b)
    {x : CubicSite} (hx : lateral x < b) :
    PulseDistance.contrast b x = shape (args R b x) * ((b:ℝ)*gap b x / R^3) := by
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have h := gapPos hx
  have sqr : latticeRadius (mirror b x)^2 - latticeRadius x^2 = 2*(b:ℝ)*gap b x := by
    rw [normSq,normSq];simp [mirror,lateral,gap]; ring
  have pos : 0 < latticeRadius x + latticeRadius (mirror b x) := by
    nlinarith only [sqr,lattice_radius_nonnegative x,lattice_radius_nonnegative (mirror b x),
      mul_pos bp (show 0 < gap b x by linarith)]
  have a := radiusPos x
  have c := radiusPos (mirror b x)
  rw [geometry,shape,args]
  simp only [← add_div,show ∀ i, latticeRadius i + 1 = radius i from fun i => add_comm ..]
  field_simp
  linear_combination scale * sqr

theorem smoothShape {t : ℝ} (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ 16*δ ≤ 1 ∧ ∀ z, Dist.dist z ((1,1,0) : ℝ × ℝ × ℝ) ≤ 16*δ →
      |shape z - scale| < t := by
  have e : ContinuousAt shape (1,1,0) := by
    unfold shape
    have den : ContinuousAt (fun z : ℝ × ℝ × ℝ => (z.1 + z.2.2)*(z.2.1 + z.2.2)*(z.1+z.2.1)) (1,1,0) := by fun_prop
    have nz : ((1:ℝ)+0)*(1+0)*(1+1) ≠ 0 := by norm_num
    exact continuousAt_const.div den nz
  obtain ⟨a,u,v⟩ := Metric.continuousAt_iff.mp e _ ht
  refine ⟨min a 1/32,by positivity, by linarith [min_le_right a (1:ℝ)],?_⟩
  intro z h
  have f := v (lt_of_le_of_lt h (by linarith [min_le_left a (1:ℝ)] : 16*(min a 1/32) < a))
  rw [Real.dist_eq,show shape (1,1,0) = scale by unfold shape;norm_num] at f
  exact f

theorem mirrorRange {b : ℤ} (hb : 0 < b) {x : CubicSite} (hx : lateral x < b) :
    radius x ≤ radius (mirror b x) ∧ radius (mirror b x) ≤ radius x + 2*gap b x := by
  have g := gapPos hx
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have u : latticeRadius (mirror b x)^2 - latticeRadius x^2 = 2*(b:ℝ)*gap b x := by
    rw [normSq,normSq];simp [mirror,lateral,gap];ring
  have d : latticeRadius (mirror b x - x)^2 = 2*gap b x^2 := by
    rw [normSq];simp [mirror,lateral,gap];ring
  unfold radius
  constructor
  · nlinarith only [u,lattice_radius_nonnegative x,lattice_radius_nonnegative (mirror b x),
      mul_pos bp (show 0 < gap b x by linarith)]
  · have e : latticeRadius (mirror b x - x) ≤ 2*gap b x := by nlinarith
    linarith only [e,lattice_radius_sub_add (mirror b x) x]

theorem nearby {i x : CubicSite} {b : ℤ} (hb : 0 < b)
    (hx : lateral x < b) {L : ℝ} (big : 2 ≤ L) (g : gap b i ≤ L)
    (close : latticeRadius (x-i) ≤ 2*L) :
    gap b x ≤ 5*L ∧ radius i - 2*L ≤ radius x ∧
    Dist.dist (args (radius i) b x) ((1,1,0) : ℝ × ℝ × ℝ) ≤ 16*L/radius i := by
  have a := (neg_le_abs (lateral (x-i):ℝ)).trans (sideRadius (x-i))
  rw [show (lateral (x-i):ℝ) = (lateral x:ℝ) - lateral i by simp [lateral];ring] at a
  have e : gap b x ≤ 5*L := by unfold gap at *;linarith
  have r := radiusPos i
  have w : latticeRadius (i-x) = latticeRadius (x-i) := by
    have d : latticeRadius (i-x)^2 = latticeRadius (x-i)^2 := by rw [normSq,normSq];simp;ring
    nlinarith only [d,lattice_radius_nonnegative (i-x),lattice_radius_nonnegative (x-i)]
  obtain ⟨p,q⟩ := mirrorRange hb hx
  have l := lattice_radius_sub_add i x
  have m := lattice_radius_sub_add x i
  rw [w] at l
  refine ⟨e,by unfold radius;linarith,?_⟩
  simp only [args,Prod.dist_eq,Real.dist_eq,max_le_iff,sub_zero,
    div_sub_one r.ne',abs_div,abs_of_pos r,div_le_div_iff_of_pos_right r,abs_le]
  unfold radius at *
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

theorem farError {t : ℝ} (ht : 0 < t) :
    ∃ M : ℝ, ∀ x, M ≤ radius x → |error x| ≤ t := by
  have s := eventually_cofinite.mp (asymptotic.eventually (Metric.ball_mem_nhds (0:ℝ) ht))
  obtain ⟨a,ha⟩ := (s.image radius).bddAbove
  refine ⟨a+1,fun x hx => ?_⟩
  by_contra! bad
  have k : x ∈ {y | ¬error y ∈ Metric.ball 0 t} := by
    simpa only [Set.mem_ofPred_eq,Metric.mem_ball,Real.dist_eq,sub_zero,not_lt] using bad.le
  linarith [show radius x ≤ a from ha (Set.mem_image_of_mem _ k)]

theorem coarseError {M t : ℝ} (ht : 0 < t) (e : ∀ x, M ≤ radius x → |error x| ≤ t)
    {b : ℤ} (hb : 0 < b) {x : CubicSite} (hx : lateral x < b) (far : M ≤ radius x) :
    |greenDiff b x - PulseDistance.contrast b x| ≤ 2*t/radius x := by
  have h := (mirrorRange hb hx).1
  have r := radiusPos x
  rw [PulseDistance.split,add_sub_cancel_left]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_div,abs_of_pos r,abs_of_pos (radiusPos (mirror b x)),two_mul,add_div]
  exact add_le_add (div_le_div_of_nonneg_right (e _ far) r.le)
    ((div_le_div_of_nonneg_right (e _ (far.trans h)) (radiusPos _).le).trans (div_le_div_of_nonneg_left ht.le r h))

def tilt (R : ℝ) (b : ℤ) := scale * b / R^3

theorem localShape {t δ : ℝ} (ht : 0 < t)
    (shapeNear : ∀ z, Dist.dist z ((1,1,0) : ℝ × ℝ × ℝ) ≤ 16*δ → |shape z - scale| < t)
    {i x : CubicSite} {b : ℤ} (hb : 0 < b) (hx : lateral x < b)
    (big : 2 ≤ δ*radius i) (small : 16*(δ*radius i) ≤ radius i)
    (g : gap b i ≤ δ*radius i) (close : latticeRadius (x-i) ≤ 2*(δ*radius i)) :
    |PulseDistance.contrast b x - tilt (radius i) b * gap b x| ≤
      3*t*gap b x / radius i^2 := by
  have u := (nearby hb hx big g close).2.2
  have r := radiusPos i
  rw [← mul_assoc,mul_div_cancel_right₀ _ r.ne'] at u
  have c := shapeNear _ u
  have w : (b:ℝ) ≤ 3*radius i := by
    have v := (le_abs_self _).trans (sideRadius i)
    unfold gap radius at *
    linarith
  have y : (0:ℝ) < b := by exact_mod_cast hb
  have z : 0 < gap b x := by linarith [gapPos hx]
  rw [shapeLaw r hb hx, tilt,show scale * b / radius i^3 * gap b x =
    scale * ((b:ℝ)*gap b x / radius i^3) by ring,← sub_mul,abs_mul,
    abs_of_pos (show 0 < (b:ℝ)*gap b x / radius i^3 by positivity)]
  refine (mul_le_mul_of_nonneg_right c.le (by positivity : 0 ≤ (b:ℝ)*gap b x / radius i^3)).trans ?_
  calc
    _ ≤ t * (3 * radius i * gap b x / radius i^3) := by gcongr
    _ = _ := by field_simp

theorem thin {t δ M : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (shapeNear : ∀ z, Dist.dist z ((1,1,0) : ℝ × ℝ × ℝ) ≤ 16*δ → |shape z - scale| < t)
    (e : ∀ x, M ≤ radius x → |error x| ≤ t*δ)
    {i : CubicSite} {b : ℤ} (hb : 0 < b) (hi : lateral i < b)
    (big : 2 ≤ δ*radius i) (small : 16*(δ*radius i) ≤ radius i) (far : M ≤ radius i/2)
    (g : gap b i ≤ δ*radius i) :
    |greenDiff b i - PulseDistance.contrast b i| ≤ 243*t*gap b i / radius i^2 := by
  let L := δ*radius i
  have r := radiusPos i
  have l : 0 < L := mul_pos hd r
  let A := 20*t / (L*radius i^2)
  have ap : 0 < A := by unfold A;positivity
  have rim (x) (hx : lateral x < b) (lo : L ≤ latticeRadius (x-i))
      (up : latticeRadius (x-i) ≤ 2*L) :
      |greenDiff b x - tilt (radius i) b * gap b x| ≤ A * wall i b L x := by
    obtain ⟨nearGap,close,_⟩ := nearby hb hx big g up
    change gap b x ≤ 5*L at nearGap
    have rx := radiusPos x
    have a := coarseError (mul_pos ht hd) e hb hx (by linarith)
    have h : 2*(t*δ)/radius x ≤ 4*t*L/radius i^2 := by
      unfold L
      field_simp
      linarith
    have c := localShape ht shapeNear hb hx big small g up
    have w : L^2 ≤ wall i b L x := by
      have gn := gapPos hx
      have u := mul_nonneg (show 0 ≤ gap b x by linarith)
        (show 0 ≤ 5*L-gap b x by exact sub_nonneg.mpr nearGap)
      unfold wall
      nlinarith only [u,pow_le_pow_left₀ l.le lo 2]
    have y : 3*t*gap b x/radius i^2 ≤ 3*t*(5*L)/radius i^2 := by gcongr
    calc
      _ ≤ _ := abs_sub_le _ (PulseDistance.contrast b x) _
      _ ≤ 4*t*L/radius i^2 + 3*t*(5*L)/radius i^2 := add_le_add (a.trans h) (c.trans y)
      _ ≤ A * L^2 := by unfold A;field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left w ap.le
  have left := interior hb hi big small ap rim
  have zero : latticeRadius (i-i)^2 = 0 := by simp [normSq]
  have right := localShape ht shapeNear hb hi big small g
    (by nlinarith only [zero,big] : latticeRadius (i-i) ≤ 2*(δ*radius i))
  have w : wall i b L i ≤ 12 * L * gap b i := by
    unfold wall
    rw [zero]
    have u : 2 ≤ L := big
    nlinarith only [u,gapPos hi,sq_nonneg (gap b i)]
  calc
    _ ≤ _ := abs_sub_le _ (tilt (radius i) b * gap b i) _
    _ ≤ A * (12*L*gap b i) + 3*t*gap b i / radius i^2 := by
      rw [abs_sub_comm (tilt _ _ * _)]
      exact add_le_add (left.trans (mul_le_mul_of_nonneg_left w ap.le)) right
    _ = _ := by unfold A;field_simp; ring

def leading (b : ℤ) (x : CubicSite) := PulseDistance.contrast b x * radius x

/-- Uniform in the moving mirror. The error carries a full factor of
    transverse separation, including when the gap stays at one. -/
theorem uniformGradient {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, ∀ {i : CubicSite}, M ≤ radius i → ∀ {b : ℤ}, 0 < b → lateral i < b →
      |PulseArm.gain b i - leading b i| ≤ ε * fraction b i := by
  let t := ε / 1024
  have ht : 0 < t := by unfold t;positivity
  obtain ⟨δ,hd,ds,shapeNear⟩ := smoothShape ht
  obtain ⟨M,e⟩ := farError (mul_pos ht hd)
  refine ⟨max (2/δ) (2*M),?_⟩
  intro i hi b hb hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
  have big := (div_le_iff₀ hd).mp h₁
  rw [mul_comm (radius i)] at big
  have r := radiusPos i
  have y : (0:ℝ) < b := by exact_mod_cast hb
  have small : 16*(δ*radius i) ≤ radius i := by
    rw [← mul_assoc];exact mul_le_of_le_one_left r.le ds
  have gap1 := gapPos hx
  have gp : 0 < gap b i := by linarith
  have bd : (b:ℝ) ≤ gap b i + 2*radius i := by
    have a := (le_abs_self _).trans (sideRadius i)
    unfold gap radius
    linarith
  rw [PulseArm.gain,leading,← sub_mul,abs_mul,abs_of_pos r,fraction]
  have f : 1024*t = ε := by unfold t;ring
  by_cases g : gap b i ≤ δ*radius i
  · have z := thin ht hd shapeNear e hb hx big small (by linarith) g
    refine (mul_le_mul_of_nonneg_right z r.le).trans ?_
    rw [← f]
    field_simp
    linarith
  · have a := coarseError (mul_pos ht hd) e hb hx (by linarith)
    refine (mul_le_mul_of_nonneg_right a r.le).trans ?_
    have c : δ * ((b:ℝ)+radius i) ≤ 4*gap b i := by
      have u := mul_le_mul_of_nonneg_left bd hd.le
      have v := mul_le_of_le_one_left gp.le (by linarith : δ ≤ 1)
      linarith
    rw [← f]
    field_simp
    linarith


/-- Use the actual near-site Green value, so even sites at the pole
    require no excision or asymptotic replacement. -/
def ratioArm (b : ℤ) (i : CubicSite) :=
  (radius (mirror b i) - radius i) / radius (mirror b i)

def profile (b : ℤ) (i : CubicSite) :=
  (radius i * c19SliceKernel i) * ratioArm b i

theorem mirrorLarge {b : ℤ} {i : CubicSite} (hi : lateral i < b) :
    (b:ℝ) ≤ 2 * radius (mirror b i) := by
  have z := (le_abs_self _).trans (sideRadius (mirror b i))
  have a : lateral (mirror b i) = 2*b-lateral i := by simp [mirror,lateral];ring
  rw [a] at z
  push_cast at z
  have p : (lateral i:ℝ) < b := by exact_mod_cast hi
  unfold radius
  linarith

theorem armBound {b : ℤ} (hb : 0 < b) {i : CubicSite} (hi : lateral i < b) :
    0 ≤ ratioArm b i ∧ ratioArm b i ≤ 6*fraction b i := by
  obtain ⟨a,c⟩ := mirrorRange hb hi
  have r := radiusPos (mirror b i)
  have g := gapPos hi
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have ip := radiusPos i
  unfold ratioArm fraction
  refine ⟨div_nonneg (sub_nonneg.mpr a) r.le,?_⟩
  calc
    _ ≤ (2*gap b i)/radius (mirror b i) :=
      div_le_div_of_nonneg_right (by linarith) r.le
    _ ≤ _ := by
      have y : 0 < gap b i := by linarith
      field_simp
      linarith [mirrorLarge hi]

theorem boundedError : ∃ H : ℝ, 0 < H ∧ ∀ i, |error i| ≤ H := by
  obtain ⟨A,ha,h⟩ := c19_slice_kernel_inverse_distance_bound
  refine ⟨A + |scale| + 1,by positivity,?_⟩
  intro i
  have a := radiusPos i
  have k : |c19SliceKernel i| ≤ A / radius i := h i
  have v := (le_div_iff₀ a).mp k
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos a,mul_comm];linarith

/-- Uniform over all input sites, all observation lengths and all
    positive impact labels above a single threshold. -/
theorem allSites {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, ∀ {b : ℤ}, 0 < b → B ≤ (b:ℝ) → ∀ {i : CubicSite}, lateral i < b →
      |PulseArm.gain b i - profile b i| ≤ ε * fraction b i := by
  obtain ⟨M,h⟩ := uniformGradient (show 0 < ε/2 by positivity)
  obtain ⟨N,e⟩ := farError (show 0 < ε/12 by positivity)
  obtain ⟨H,hp,bound⟩ := boundedError
  let D := max (max M N) 1
  have pos : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (8*D) (16*H*D/ε),?_⟩
  intro b hb big i hi
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have r := radiusPos i
  have m := radiusPos (mirror b i)
  have f := (fractionRange hb hi).1
  by_cases far : D ≤ radius i
  · have y := (max_le_iff.mp (max_le_iff.mp far).1)
    have a := h y.1 hb hi
    have z : leading b i - profile b i = -error i * ratioArm b i := by
      unfold leading profile error ratioArm PulseDistance.contrast
      field_simp
      ring
    have v := abs_sub_le (PulseArm.gain b i) (leading b i) (profile b i)
    rw [z,abs_mul,abs_neg,abs_of_nonneg (armBound hb hi).1] at v
    linarith only [v,a,mul_le_mul (e i y.2) (armBound hb hi).2 (armBound hb hi).1
      (show 0 ≤ ε/12 by positivity)]
  · obtain ⟨k,w⟩ := max_le_iff.mp big
    have z : PulseArm.gain b i - profile b i =
        (error i - error (mirror b i)) * radius i / radius (mirror b i) := by
      unfold PulseArm.gain profile error ratioArm greenDiff
      field_simp
      ring
    have arm : 1/4 ≤ fraction b i := by
      have v := (le_abs_self _).trans (sideRadius i)
      rw [fraction,le_div_iff₀ (by positivity)]
      unfold gap radius at *
      linarith
    rw [z,abs_div,abs_mul,abs_of_pos r,abs_of_pos m]
    have small : |error i - error (mirror b i)| ≤ 2*H :=
      (abs_sub _ _).trans (by linarith [bound i,bound (mirror b i)])
    apply le_trans _ (mul_le_mul_of_nonneg_left arm he.le)
    refine (div_le_div_of_nonneg_right
      (mul_le_mul small (le_of_not_ge far) r.le (by positivity)) m.le).trans ?_
    have a := (div_le_iff₀ he).mp w
    rw [div_le_iff₀ m]
    linarith only [a, mul_le_mul_of_nonneg_right (mirrorLarge hi) he.le]

/-- The four denominators, both fields and all times remain inside paired.
    Pair opposite depths *before* taking any absolute values. -/
def signed (p : Sample) (j : CubicSite) :=
  ∑ i ∈ support p j, profile (lateral j) i * paired p j i

def sensitivity (p : Sample) (j : CubicSite) :=
  ∑ i ∈ support p j, fraction (lateral j) i * |paired p j i|

theorem wholePulse {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, ∀ (p : Sample) j, p.x.j = setup j → p.x.b = lateral j → B ≤ (p.x.b:ℝ) →
      |Passage.beam p - signed p j| ≤ ε * sensitivity p j := by
  obtain ⟨B,h⟩ := allSites he
  refine ⟨B,?_⟩
  intro p j s b far
  rw [b] at far
  rw [PulseArm.response p j s b,signed,← Finset.sum_sub_distrib,sensitivity,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← sub_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h (b ▸ p.positiveImpact) far (retained hi)) (abs_nonneg _)

section Limits
variable {ι : Type} {F : Filter ι} {p : ι → Sample} {j : ι → CubicSite}
  (launch : ∀ᶠ k in F, (p k).x.j = setup (j k) ∧ (p k).x.b = lateral (j k))
  (remote : Tendsto (fun k => ((p k).x.b:ℝ)) F atTop)
  {H : ℝ} (hp : 0 < H) (stable : ∀ᶠ k in F, sensitivity (p k) (j k) ≤ H)

include launch remote hp stable in
theorem remainder :
    Tendsto (fun k => Passage.beam (p k) - signed (p k) (j k)) F (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨B,e⟩ := wholePulse (show 0 < ε/2/H by positivity)
  filter_upwards [launch,remote.eventually (eventually_ge_atTop B),stable] with k a g t
  rw [Real.dist_eq,sub_zero]
  have u := (e _ _ a.1 a.2 g).trans (mul_le_mul_of_nonneg_left t (by positivity))
  rw [div_mul_cancel₀ _ hp.ne'] at u
  exact u.trans_lt (half_lt_self he)

include launch remote hp stable in
theorem angleLaw (n : ι → ℕ) (align : ∀ᶠ k in F, Ranging.Aligned (p k) (n k)) :
    Tendsto (fun k => (p k).impact * PulseDistance.angle (p k) (n k) -
      signed (p k) (j k) / Real.sqrt 2) F (𝓝 0) := by
  have a := (remainder launch remote hp stable).div_const (Real.sqrt 2)
  rw [zero_div] at a
  apply a.congr'
  filter_upwards [align] with k h
  rw [PulseDistance.measured _ h];ring

include launch remote hp stable in
theorem coefficientIff (mesh : ι → ℕ) (ω : ι → ℝ)
    (align : ∀ᶠ k in F, Ranging.Aligned (p k) (mesh k))
    (sm : ∀ᶠ k in F, Passage.Smooth (p k).p)
    {A : ℝ} (pos : 0 < A)
    (matter : Tendsto (fun k => Passage.impulse (p k) (mesh k) / (p k).p.count) F (𝓝 A))
    (c : ℝ) :
    Tendsto (fun k => Joint.optical (p k) (ω k) / Joint.material (p k)) F (𝓝 c) ↔
      Tendsto (fun k => signed (p k) (j k)) F (𝓝 (c / 4 * A)) := by
  have d := remainder launch remote hp stable
  constructor
  · intro h
    have u := Passage.calibration p mesh align sm matter
    have z := u.eventually (lt_mem_nhds (by positivity : 0 < (1/Real.sqrt 2) * (A/4)))
    have v := ((h.mul u).const_mul (Real.sqrt 2)).sub d
    rw [sub_zero,show Real.sqrt 2 * (c * (1/Real.sqrt 2 * (A/4))) = c / 4 * A by
      field_simp] at v
    apply v.congr'
    filter_upwards [align,z] with k a hk
    have t : Joint.material (p k) ≠ 0 := right_ne_zero_of_mul hk.ne'
    rw [show Joint.optical (p k) (ω k) / Joint.material (p k) *
         (Release.conversion (mesh k) * Joint.material (p k)) =
         Release.conversion (mesh k) * Joint.optical (p k) (ω k) by field_simp,
        Passage.opticalLaw _ a]
    field_simp
    ring
  · intro h
    apply Passage.coefficient p mesh align sm ω c pos matter
    have e := (d.add h).sub (matter.const_mul (c/4))
    simpa only [zero_add,sub_self,sub_add_cancel] using e

end Limits

end LightDeflection.TurnGradient

