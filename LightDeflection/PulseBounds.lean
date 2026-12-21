import LightDeflection.PulseSource
noncomputable section
namespace LightDeflection.PulseBounds
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseSource
open LightDeflection.Joint
set_option maxHeartbeats 420000
variable {j : CubicSite}

theorem symmetric (i k : CubicSite) : stencil i k = stencil k i := by
  unfold stencil
  apply Fintype.sum_equiv revPerm
  intro d
  have t : k = nb i d ↔ i = nb k (c19Reverse d) := by
    constructor
    · rintro rfl; exact (reverseSite _ _).symm
    · rintro rfl
      have e : c19Reverse (c19Reverse d) = d := revPerm.left_inv d
      simpa only [e] using (reverseSite k (c19Reverse d)).symm
  simp only [normalizedWeight,show revPerm d = c19Reverse d from rfl,weightBack,t,eq_comm (a:=k) (b:=i)]

theorem reflected (b : ℤ) (i k : CubicSite) :
    stencil (mirror b i) (mirror b k) = stencil i k := by
  symm
  unfold stencil
  apply Fintype.sum_equiv flipDir
  intro d
  simp only [normalizedWeight,keepWeight,← mirroredNeighbor,
    (Function.Involutive.injective (twice b)).eq_iff]

theorem reciprocity (i k : Inner j) : mat j i k = mat j k i := by
  unfold mat halfStencil
  rw [symmetric i.val k.val,symmetric _ (mirror _ _),← reflected (lateral j) (mirror _ _) i.val,twice]

def source (j : CubicSite) (i : Inner j) := coeff j i.val
abbrev A (j : CubicSite) := op (mat j)

theorem equation (j : CubicSite) : A j (PulseSource.correction j) = PulseBounds.source j := by
  funext i
  have a := cancel j i
  rw [residue,sub_eq_zero] at a
  change ∑ k : Inner j, mat j i k * PulseSource.correction j k = coeff j i.val
  rw [a]
  exact Finset.sum_congr rfl fun k _ => by rw [reciprocity]; rfl

theorem distance {m : ℕ} {i} (h : i ∈ reach (tandem j) m) :
    depth j - 2 - 2*(m:ℤ) ≤ depth i ∧ depth i ≤ depth j + 2*(m:ℤ) := by
  induction m generalizing i with
  | zero =>
    simp only [reach,tandem,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · omega
    · rw [retreat]; omega
  | succ m ih =>
    rcases Finset.mem_union.mp h with a|a
    · have := ih a; omega
    obtain ⟨k,hk,e⟩ := Finset.mem_biUnion.mp a
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp e
    have := ih hk
    have := Dynamic.bounds d
    rw [stepDepth]
    omega

/-- Depth is a stencil label. The radius 19 below comes from the extent
    of the two-site launch plus nine stencil expansions. -/
def parabola (j : CubicSite) (z : ℤ) := (361 - ((z:ℝ) - (depth j:ℝ) + 1)^2)/4
def barrier (j : CubicSite) (i : Inner j) := parabola j (depth i.val)

theorem depthCap (i : Inner j) : 18 ≤ barrier j i ∧ barrier j i ≤ 361/4 := by
  have h := distance (j:=j) (m:=8) (i:=i.val) (Finset.mem_filter.mp i.property).1
  have q : |(depth i.val:ℝ) - (depth j:ℝ) + 1| ≤ 17 := by
    rw [abs_le]
    constructor <;> exact_mod_cast (by omega : _)
  unfold barrier parabola
  constructor
  · linarith only [sq_le_sq.mpr (q.trans (le_abs_self _))]
  · linarith only [sq_nonneg ((depth i.val:ℝ) - (depth j:ℝ) + 1)]

theorem projectBound (i : Inner j) (d : C19Neighbor) :
    spread (barrier j) (nb i.val d) ≤ parabola j (depth (nb i.val d)) := by
  rcases spreadRange (barrier j) (nb i.val d) with z|⟨k,h,e⟩|⟨k,h,e⟩
  · have a := distance (neighbor (m:=8) (j:=j) (i:=i.val) (Finset.mem_filter.mp i.property).1 d)
    have q : |(depth (nb i.val d):ℝ) - (depth j:ℝ) + 1| ≤ 19 := by
      rw [abs_le]
      constructor <;> exact_mod_cast (by omega : _)
    rw [z,parabola]
    linarith only [sq_le_sq.mpr (q.trans (le_abs_self _))]
  · rw [e,← h];exact le_rfl
  · rw [e,← h,sameDepth]
    change -barrier j k ≤ barrier j k
    linarith only [(depthCap k).1]

theorem curvature (i : Inner j) : 1 ≤ A j (barrier j) i := by
  have eq : ∑ d : C19Neighbor, normalizedWeight d *
      (barrier j i - parabola j (depth (nb i.val d))) = 1 := by
    have t (d : C19Neighbor) (x y : ℝ) :
        normalizedWeight d * (x-y) = (c19Weight d*x-c19Weight d*y)/6 := by
      unfold normalizedWeight;ring
    simp only [t,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul]
    rw [Carrier.total,Receiver.layerSum]
    unfold barrier parabola
    push_cast
    ring
  change 1 ≤ ∑ k, halfStencil (lateral j) i.val k.val * barrier j k
  rw [row,← eq]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (projectBound i d) _) (div_nonneg (wPos d).le (by norm_num))

theorem other (i l : Inner j) (ne : l ≠ i) : mat j i l ≤ 0 := by
  let k := l.val
  have a : lateral k < lateral j := sideLt l
  have b := sideLt i
  have n : k ≠ i.val := fun e => ne (Subtype.ext e)
  change halfStencil (lateral j) i.val k ≤ 0
  have r : lateral (mirror (lateral j) k) = 2*lateral j - lateral k := by
    simp [lateral,mirror]; ring
  have q : mirror (lateral j) k ≠ i.val := fun e => by rw [e] at r; omega
  have z (d) : mirror (lateral j) k ≠ nb i.val d := by
    intro eq
    have m : lateral j < lateral (nb i.val d) := by rw [← eq,r]; omega
    have v : c19Coord 1 d-c19Coord 2 d ≤ 2 ∧
        (c19Coord 1 d-c19Coord 2 d = 2 → d = 16) :=
      (show ∀ d, c19Coord 1 d-c19Coord 2 d ≤ 2 ∧
        (c19Coord 1 d-c19Coord 2 d = 2 → d = 16) by decide) d
    simp only [lateral,stepAt] at b m
    have t : d = 16 := v.2 (by omega)
    subst d
    have w : nb i.val 16 = mirror (lateral j) i.val := by
      funext l
      fin_cases l <;> norm_num [mirror,lateral,stepAt,c19Coord] <;> omega
    exact n ((Function.Involutive.injective (twice _)) (eq.trans w))
  simp only [halfStencil,stencil,ite_eq_right n,ite_eq_right q,ite_eq_right (z _),
    sub_self,mul_zero,Finset.sum_const_zero,sub_zero]
  apply Finset.sum_nonpos
  intro d _
  apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg (wPos d).le (by norm_num))
  split <;> norm_num


theorem diagonal (i : Inner j) : mat j i i ≤ 8 := by
  have h : ∑ d : C19Neighbor, 2 * normalizedWeight d = 8 := by
    simp only [normalizedWeight,← mul_div_assoc,← Finset.sum_div,← Finset.mul_sum,
      Carrier.total]
    norm_num
  rw [← h,mat,halfStencil,stencil,stencil,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro d _
  have p : 0 ≤ normalizedWeight d := div_nonneg (wPos d).le (by norm_num)
  split_ifs <;> linarith

abbrev Vec (j : CubicSite) := Inner j → ℝ
abbrev job (j : CubicSite) := PulseSource.correction j

/-- An algebraic operator on coefficients. Its powers are unrelated to time updates. -/
def smooth (j : CubicSite) : Vec j →ₗ[ℝ] Vec j :=
  LinearMap.id - (1/8:ℝ) • A j

theorem formula (x : Vec j) (i : Inner j) : smooth j x i = x i - 1/8 * A j x i := rfl

theorem positive (x : Vec j) (h : ∀ i, 0 ≤ x i) (i : Inner j) :
    0 ≤ smooth j x i := by
  have m : A j x i ≤ mat j i i * x i := by
    change ∑ k, mat j i k * x k ≤ _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    apply add_le_of_nonpos_right
    apply Finset.sum_nonpos
    intro k hk
    exact mul_nonpos_of_nonpos_of_nonneg (other i k (Finset.mem_erase.mp hk).1) (h k)
  rw [formula]
  linarith only [m,mul_le_mul_of_nonneg_right (diagonal i) (h i)]

theorem monotone (x y : Vec j) (h : ∀ i, x i ≤ y i) (i : Inner j) :
    smooth j x i ≤ smooth j y i := by
  have a := positive (y-x) (fun k => sub_nonneg.mpr (h k)) i
  rw [map_sub,Pi.sub_apply] at a
  exact sub_nonneg.mp a

def rate : ℝ := 721/722

theorem contracts (i : Inner j) : smooth j (barrier j) i ≤ rate * barrier j i := by
  rw [formula,rate]
  linarith only [curvature i,(depthCap i).2]

theorem stepBound (x : Vec j) {r : ℝ} (p : 0 ≤ r)
    (a : ∀ i, |x i| ≤ r * barrier j i) (i : Inner j) :
    |smooth j x i| ≤ (r * rate) * barrier j i := by
  have b := monotone x (r • barrier j) (fun k => (abs_le.mp (a k)).2) i
  have c := monotone (-(r • barrier j)) x (fun k => (abs_le.mp (a k)).1) i
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at b
  rw [map_neg,map_smul,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at c
  rw [abs_le]
  constructor <;> linarith only [b,c,mul_le_mul_of_nonneg_left (contracts i) p]

/-- A bound on the inverse from the C19 rows, without any positivity assumption on x. -/
theorem inverseBound (x : Vec j) {r : ℝ}
    (h : ∀ i, |A j x i| ≤ r) (i : Inner j) :
    |x i| ≤ r * barrier j i := by
  let f := fun k => |x k| / barrier j k
  obtain ⟨l,_,m⟩ := Finset.univ.exists_max_image f ⟨i,Finset.mem_univ _⟩
  have pos (k : Inner j) : 0 < barrier j k := by linarith only [(depthCap k).1]
  have bound (k) := (div_le_iff₀ (pos k)).mp (m k (Finset.mem_univ _))
  have a : 0 ≤ f l := div_nonneg (abs_nonneg _) (pos l).le
  have b : f l * barrier j l = |x l| := div_mul_cancel₀ _ (pos l).ne'
  have u := monotone x (f l • barrier j) (fun k => (abs_le.mp (bound k)).2) l
  have v := monotone (-(f l • barrier j)) x (fun k => (abs_le.mp (bound k)).1) l
  rw [map_smul,Pi.smul_apply,smul_eq_mul,formula,formula] at u
  rw [map_neg,map_smul,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,formula,formula] at v
  have e : f l ≤ r := by
    rcases le_total 0 (x l) with z|z
    · rw [abs_of_nonneg z] at b
      linarith only [b,u,(abs_le.mp (h l)).2,mul_le_mul_of_nonneg_left (curvature l) a]
    · rw [abs_of_nonpos z] at b
      linarith only [b,v,(abs_le.mp (h l)).1,mul_le_mul_of_nonneg_left (curvature l) a]
  exact (bound i).trans (mul_le_mul_of_nonneg_right e (pos i).le)

def size (j : CubicSite) := ∑ i : Inner j, |PulseBounds.source j i|
def poly (j : CubicSite) : ℕ → Vec j
  | 0 => 0
  | n+1 => (1/8:ℝ) • PulseBounds.source j + smooth j (poly j n)

theorem sizeNonneg (j : CubicSite) : 0 ≤ size j := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem initial (i : Inner j) : |job j i| ≤ size j * barrier j i := by
  apply inverseBound
  intro k
  rw [job,equation]
  exact Finset.single_le_sum (f:=fun l => |PulseBounds.source j l|)
    (fun l _ => abs_nonneg _) (Finset.mem_univ k)

theorem fixedPoint (j : CubicSite) :
    (1/8:ℝ) • PulseBounds.source j + smooth j (job j) = job j := by
  funext i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,formula,job,equation]
  ring

theorem error (j : CubicSite) (n : ℕ) (i : Inner j) :
    |job j i - poly j n i| ≤ (size j * rate^n) * barrier j i := by
  induction n generalizing i with
  | zero => simpa [poly] using initial i
  | succ n h =>
    have e : job j - poly j (n+1) = smooth j (job j - poly j n) := by
      rw [poly,map_sub]
      nth_rw 1 [← fixedPoint j]
      abel
    have p := mul_nonneg (sizeNonneg j) (pow_nonneg (show 0 ≤ rate by norm_num [rate]) n)
    have a := stepBound (job j - poly j n) p h i
    rw [← e,Pi.sub_apply,mul_assoc (size j),← pow_succ] at a
    exact a

def measured (j : CubicSite) (x : Vec j) :=
  ∑ i : Inner j, PulseSource.weight j i * x i
def scale (j : CubicSite) := measured j (barrier j)

theorem scaleBounds (j : CubicSite) (hj : 0 < lateral j) :
    0 < scale j ∧ scale j ≤ 361/4 * ∑ i : Inner j, PulseSource.weight j i := by
  unfold scale measured
  constructor
  · apply lt_of_lt_of_le (mul_pos (positiveMass j hj) (by norm_num : (0:ℝ) < 18))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (depthCap i).1 (weightNonneg j hj i)
  · rw [mul_comm,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (depthCap i).2 (weightNonneg j hj i)

theorem combine (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0)
    (x : Vec j) (r : ℝ) (bound : ∀ i, |job j i - x i| ≤ r * barrier j i) :
    |PulseInteractions.test j - measured j x| ≤ r * scale j := by
  rw [allTerms j hj far,scale,measured,measured,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul,abs_of_nonneg (weightNonneg j hj i),mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (bound i) (weightNonneg j hj i)

theorem certificate (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0)
    (x : Vec j) (r : ℝ) (h : ∀ i, |PulseBounds.source j i - A j x i| ≤ r) :
    |PulseInteractions.test j - measured j x| ≤ r * scale j := by
  apply combine j hj far
  intro i
  apply inverseBound (job j - x)
  intro k
  rw [map_sub,job,equation,Pi.sub_apply]
  exact h k

def approximation (j : CubicSite) (n : ℕ) := measured j (poly j n)
def radius (j : CubicSite) (n : ℕ) := (size j * rate^n) * scale j

theorem enclosed (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) (n : ℕ) :
    |PulseInteractions.test j - approximation j n| ≤ radius j n :=
  combine j hj far _ _ (error j n)

theorem shrinks (j : CubicSite) : Tendsto (radius j) atTop (𝓝 0) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ rate by norm_num [rate])
    (show rate < 1 by norm_num [rate])
  simpa only [mul_zero,zero_mul] using! (a.const_mul (size j)).mul_const (scale j)

theorem positiveIff (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    0 < PulseInteractions.test j ↔ ∃ n, radius j n < approximation j n := by
  constructor
  · intro p
    obtain ⟨n,h⟩ := ((shrinks j).eventually (gt_mem_nhds (half_pos p))).exists
    exact ⟨n,by linarith only [h,(abs_le.mp (enclosed j hj far n)).2]⟩
  · rintro ⟨n,h⟩
    linarith only [h,(abs_le.mp (enclosed j hj far n)).1]

theorem negativeIff (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    PulseInteractions.test j < 0 ↔ ∃ n, approximation j n < -radius j n := by
  constructor
  · intro p
    obtain ⟨n,h⟩ := ((shrinks j).eventually (gt_mem_nhds (half_pos (neg_pos.mpr p)))).exists
    exact ⟨n,by linarith only [h,(abs_le.mp (enclosed j hj far n)).1]⟩
  · rintro ⟨n,h⟩
    linarith only [h,(abs_le.mp (enclosed j hj far n)).2]

theorem nullIff (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    PulseInteractions.test j = 0 ↔ ∀ n, |approximation j n| ≤ radius j n := by
  constructor
  · intro h n
    simpa only [h,zero_sub,abs_neg] using enclosed j hj far n
  · intro h
    rcases lt_trichotomy (PulseInteractions.test j) 0 with l|l|l
    · obtain ⟨n,k⟩ := (negativeIff j hj far).mp l
      exact ((abs_le.mp (h n)).1.not_gt k).elim
    · exact l
    · obtain ⟨n,k⟩ := (positiveIff j hj far).mp l
      exact ((abs_le.mp (h n)).2.not_gt k).elim

theorem direction (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) (ω : ℝ) :
    Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0 ↔
      ∃ n, radius j n < approximation j n := by
  rw [PulseInteractions.inward j far,positiveIff j hj far]

theorem relative (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, |PulseRatio.adjustment j -
       (approximation j n - PulseOverlap.balance j 9)| < e * (-PulseOverlap.balance j 9) := by
  have a : PulseOverlap.balance j 9 < 0 :=
    (PulseRatio.signedBase j hj far).trans
      (mul_neg_of_pos_of_neg (by norm_num) (PulseSlice.firstNeg j hj))
  filter_upwards [(shrinks j).eventually (gt_mem_nhds (mul_pos he (neg_pos.mpr a)))] with n hn
  rw [show PulseRatio.adjustment j - (approximation j n - PulseOverlap.balance j 9) =
      PulseInteractions.test j - approximation j n by rw [PulseRatio.combined j far];ring]
  exact (enclosed j hj far n).trans_lt hn

end LightDeflection.PulseBounds
