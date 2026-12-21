import LightDeflection.PulseDistance
noncomputable section
namespace LightDeflection.PulseArm
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Joint LightDeflection.PulseDistance
open LightDeflection.Dynamic.Flyby.Modes (setup)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 900000

/- Uniform control across the mirror. The pole is kept outside the comparison
   ball. The quadratic also controls the edge that jumps across the mirror. -/
def gap (b : ℤ) (x : CubicSite) : ℝ := (b:ℝ) - lateral x

def shield (i : CubicSite) (b : ℤ) (x : CubicSite) : ℝ :=
  latticeRadius (x-i)^2 + 2 + 2 * gap b x * (radius i - gap b x)

theorem gapPos {b : ℤ} {x : CubicSite} (h : lateral x < b) : 1 ≤ gap b x := by
  unfold gap
  exact_mod_cast (show 1 ≤ b - lateral x by omega)

theorem sideRadius (x : CubicSite) : |(lateral x:ℝ)| ≤ 2*latticeRadius x := by
  have s : (lateral x:ℝ)^2 ≤ 2*latticeRadius x^2 := by
    rw [normSq]; simp only [lateral,Int.cast_sub]
    nlinarith [sq_nonneg ((x 1:ℝ)+x 2),sq_nonneg (x 0:ℝ)]
  nlinarith only [s, sq_abs (lateral x:ℝ), lattice_radius_nonnegative x, sq_nonneg (latticeRadius x)]

theorem move (x : CubicSite) (d : C19Neighbor) : latticeRadius (nb x d - x) ≤ 2 := by
  have u : latticeRadius (nb x d - x)^2 ≤ 4 := by
    rw [normSq]
    simp only [Pi.sub_apply,stepAt,add_sub_cancel_left]
    fin_cases d <;> norm_num [c19Coord]
  nlinarith

theorem shieldLaw (i : CubicSite) (b : ℤ) (x : CubicSite) :
    (∑ d, normalizedWeight d * (shield i b x - shield i b (nb x d))) = 2 := by
  have algebra (a c e t r : ℝ) :
      (∑ d : C19Neighbor, normalizedWeight d *
        ((a^2+c^2+e^2 + 2*t*(r-t)) -
          ((a+c19Coord 0 d)^2+(c+c19Coord 1 d)^2+(e+c19Coord 2 d)^2 +
           2*(t-skew d)*(r-(t-skew d))))) = 2 := by
    norm_num [C19Neighbor,Fin.sum_univ_succ,normalizedWeight,c19Weight,skew,c19Coord]
    ring
  rw [← algebra ((x 0:ℝ)-i 0) ((x 1:ℝ)-i 1) ((x 2:ℝ)-i 2) (gap b x) (radius i)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [shield,normSq,gap,lateralStep,Pi.sub_apply,stepAt,Int.cast_sub,Int.cast_add]
  ring

theorem crossing {b : ℤ} {x : CubicSite} (hi : lateral x < b)
    {d : C19Neighbor} (hd : b < lateral (nb x d)) :
    nb x d = mirror b x ∧ gap b x = 1 ∧ gap b (nb x d) = -1 := by
  have r : ∀ t, skew t ≤ 2 ∧ (skew t = 2 → t = 16) := by decide
  rw [lateralStep] at hd
  have k := r d
  have a : skew d = 2 := by omega
  have v : lateral x = b-1 := by omega
  refine ⟨?_,by rw [gap,v]; push_cast;ring,by rw [gap,lateralStep,v,a];push_cast;ring⟩
  obtain rfl := k.2 a
  unfold lateral at v
  funext l
  fin_cases l <;> norm_num [mirror,stepAt,c19Coord] <;> omega

theorem near {i x : CubicSite} {b : ℤ} (g : 8 * gap b i < radius i)
    (h : 4 * latticeRadius (x-i) ≤ radius i) :
    gap b x ≤ radius i ∧ radius i ≤ 2 * radius x := by
  have z := (neg_le_abs (lateral (x-i):ℝ)).trans (sideRadius (x-i))
  rw [show (lateral (x-i):ℝ) = (lateral x:ℝ) - lateral i by simp [lateral];ring] at z
  unfold gap at *
  have a := lattice_radius_sub_add i x
  have w : latticeRadius (i-x) = latticeRadius (x-i) := by
    have d : latticeRadius (i-x)^2 = latticeRadius (x-i)^2 := by rw [normSq,normSq];simp;ring
    nlinarith only [d,lattice_radius_nonnegative (i-x),lattice_radius_nonnegative (x-i)]
  rw [w] at a
  have u := radiusPos i
  unfold radius at *
  constructor <;> linarith

theorem coarse {M : ℝ} (m : 0 < M) (bound : ∀ i, |c19SliceKernel i| ≤ M/radius i)
    {b : ℤ} (hb : 0 < b) (x : CubicSite) (h : lateral x < b) :
    greenDiff b x ≤ 2*M/radius x := by
  have r := (radialArm hb x h).1
  rw [geometry] at r
  have hp : 0 < scale := by unfold scale; positivity
  have inc := sub_pos.mp (pos_of_mul_pos_right ((div_pos_iff_of_pos_right
    (mul_pos (radiusPos _) (radiusPos _))).mp r) hp.le)
  have le : radius x ≤ radius (mirror b x) := by unfold radius;linarith
  have z := (bound (mirror b x)).trans (div_le_div_of_nonneg_left m.le (radiusPos x) le)
  unfold greenDiff
  rw [two_mul,add_div]
  exact sub_le_iff_le_add.mpr (by linarith only [(le_abs_self _).trans (bound x), (neg_le_abs _).trans z])

def inside (i : CubicSite) (b : ℤ) := {x : CubicSite | lateral x < b ∧
  8*latticeRadius (x-i) < radius i}

theorem finite (i : CubicSite) (b : ℤ) : (inside i b).Finite := by
  have f := eventually_cofinite.mp ((tendsto_atTop.1 lattice_radius_tendsto) (2 * radius i))
  apply f.subset
  intro x hx
  have h := hx.2
  change ¬ 2 * radius i ≤ latticeRadius x
  unfold radius at *
  linarith only [h,lattice_radius_sub_add x i,lattice_radius_nonnegative i]

theorem edge {M : ℝ} (m : 0 < M) (bound : ∀ i, |c19SliceKernel i| ≤ M/radius i)
    {b : ℤ} (hb : 0 < b) {i x : CubicSite} (g : 8 * gap b i < radius i)
    (h : lateral x < b) (lo : radius i ≤ 8*latticeRadius (x-i))
    (hi : 4*latticeRadius (x-i) ≤ radius i) :
    greenDiff b x ≤ (256*M / radius i^3) * shield i b x := by
  obtain ⟨v,w⟩ := near g hi
  have a := radiusPos i
  have l := radiusPos x
  have e : radius i^2 ≤ 64 * shield i b x := by
    have r := gapPos h
    have q := mul_nonneg (show 0 ≤ gap b x by linarith) (sub_nonneg.mpr v)
    unfold shield
    nlinarith only [q,pow_le_pow_left₀ a.le lo 2]
  refine (coarse m bound hb _ h).trans (le_trans (b:=4*M/radius i) ?_ ?_)
  · field_simp
    linarith
  · field_simp
    linarith

theorem comparison {M : ℝ} (m : 0 < M) (bound : ∀ i, |c19SliceKernel i| ≤ M/radius i)
    {b : ℤ} (hb : 0 < b) {i : CubicSite} (hi : lateral i < b)
    (large : 16 ≤ radius i) (g : 8 * gap b i < radius i) :
    greenDiff b i ≤ (256*M / radius i^3) * shield i b i := by
  let A := 256*M / radius i^3
  have ap : 0 < A := div_pos (by positivity) (pow_pos (radiusPos i) _)
  let f := fun x => greenDiff b x - A * shield i b x
  have z : latticeRadius (i-i)^2 = 0 := by simp [normSq]
  have ini : i ∈ inside i b := ⟨hi, by nlinarith⟩
  obtain ⟨x,hx,top⟩ := (finite i b).toFinset.exists_max_image f
    ⟨i,(finite i b).mem_toFinset.mpr ini⟩
  obtain ⟨leftx,close⟩ := (finite i b).mem_toFinset.mp hx
  by_contra! fail
  have pos : 0 < f x := lt_of_lt_of_le (sub_pos.mpr fail) (top i ((finite i b).mem_toFinset.mpr ini))
  have nz : x ≠ 0 := by
    intro eq
    subst x
    have k : latticeRadius ((0:CubicSite)-i)^2 = latticeRadius i^2 := by simp [normSq]
    unfold radius at close large
    nlinarith only [k,close,large,lattice_radius_nonnegative ((0:CubicSite)-i)]
  have localMax (d : C19Neighbor) : f (nb x d) ≤ f x := by
    have r := lattice_radius_sub_add (nb x d - i) (x-i)
    rw [show nb x d - i - (x-i) = nb x d - x by abel] at r
    have nearD : 4*latticeRadius (nb x d-i) ≤ radius i := by linarith only [r,close,move x d,large]
    rcases lt_trichotomy (lateral (nb x d)) b with l|l|l
    · by_cases v : 8 * latticeRadius (nb x d-i) < radius i
      · exact top _ ((finite i b).mem_toFinset.mpr ⟨l,v⟩)
      · exact (sub_nonpos.mpr (edge m bound hb g l (le_of_not_gt v) nearD)).trans pos.le
    · have u : 0 ≤ shield i b (nb x d) := by
        rw [shield,gap,l];simp; positivity
      apply le_trans _ pos.le
      change greenDiff b (nb x d) - A * shield i b (nb x d) ≤ 0
      rw [greenDiff,fixedMirror l,sub_self]
      exact sub_nonpos.mpr (mul_nonneg ap.le u)
    · obtain ⟨q,v,w⟩ := crossing leftx l
      have n : 0 ≤ shield i b x + shield i b (nb x d) := by
        rw [shield,shield,v,w]
        linarith only [sq_nonneg (latticeRadius (x-i)),sq_nonneg (latticeRadius (nb x d-i))]
      have y : greenDiff b (nb x d) = -greenDiff b x := by rw [q,greenDiff,greenDiff,twice];ring
      unfold f at pos ⊢
      rw [y]
      linarith only [pos,mul_nonneg ap.le n]
  have nonneg : 0 ≤ ∑ d, normalizedWeight d * (f x - f (nb x d)) :=
    Finset.sum_nonneg fun d _ => mul_nonneg
      (by unfold normalizedWeight c19Weight; split <;> norm_num) (sub_nonneg.mpr (localMax d))
  have lap : (∑ d, normalizedWeight d * (greenDiff b x - greenDiff b (nb x d))) = 0 := by
    have e := greenEquation hb x leftx
    rw [ite_eq_right nz] at e
    exact e
  have eq : (∑ d, normalizedWeight d * (f x - f (nb x d))) = 0 - A * 2 := by
    rw [← lap,← shieldLaw i b x,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by unfold f;ring
  linarith only [nonneg,eq,ap]

/-- The inverse-radius envelope gains an extra factor of the transverse
    separation over radius. This holds down to one lattice step. -/
theorem gradient {M : ℝ} (m : 0 < M) (bound : ∀ i, |c19SliceKernel i| ≤ M/radius i)
    {b : ℤ} (hb : 0 < b) {i : CubicSite} (hi : lateral i < b) :
    greenDiff b i * radius i ^ 2 ≤ 1024*M*gap b i := by
  have u := radiusPos i
  have d := gapPos hi
  have a : 0 < gap b i := by linarith
  have k := (le_div_iff₀ u).mp (coarse m bound hb i hi)
  by_cases q : 16 ≤ radius i ∧ 8 * gap b i < radius i
  · have z := comparison m bound hb hi q.1 q.2
    have e : shield i b i ≤ 4 * gap b i * radius i := by
      have v := q.1
      rw [shield,show latticeRadius (i-i)^2 = 0 by simp [normSq]]
      nlinarith only [v,d,mul_le_mul_of_nonneg_right d u.le,sq_nonneg (gap b i)]
    refine (mul_le_mul_of_nonneg_right (z.trans
      (mul_le_mul_of_nonneg_left e (by positivity))) (sq_nonneg _)).trans ?_
    exact le_of_eq (by field_simp;ring)
  · have t : radius i ≤ 16 * gap b i := by
      push Not at q
      by_cases h : 16 ≤ radius i
      · linarith only [q h,d]
      · linarith
    rw [sq,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right k u.le).trans (by nlinarith only [mul_le_mul_of_nonneg_left t m.le,mul_pos m a])

/-- One global constant. No compactness hypothesis on the pulse or its response. -/
theorem sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℤ}, 0 < b → ∀ {i : CubicSite}, lateral i < b →
      greenDiff b i ≤ C * gap b i / (radius i * ((b:ℝ) + radius i)) := by
  obtain ⟨A,ha,h⟩ := c19_slice_kernel_inverse_distance_bound
  let M := A+1
  have m : 0 < M := by unfold M; linarith
  have bound (x) : |c19SliceKernel x| ≤ M/radius x :=
    (h x).trans (div_le_div_of_nonneg_right (by unfold M;linarith) (radiusPos x).le)
  refine ⟨3074*M,by positivity,?_⟩
  intro b hb i hi
  have g := gradient m bound hb hi
  have u := radiusPos i
  have hp := sub_pos.mpr (greenOrder hb i hi)
  change 0 < greenDiff b i at hp
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have k := (le_div_iff₀ u).mp (coarse m bound hb i hi)
  have a : 0 ≤ gap b i := by linarith only [gapPos hi]
  have v : (b:ℝ) + radius i ≤ gap b i + 3*radius i := by
    have w := (le_abs_self _).trans (sideRadius i)
    unfold radius gap
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left v (mul_pos hp u).le,mul_le_mul_of_nonneg_right k a,g]

/-- A dimensionless factor with saturation for remote sites. -/
def fraction (b : ℤ) (i : CubicSite) := gap b i / ((b:ℝ) + radius i)

theorem fractionRange {b : ℤ} (hb : 0 < b) {i : CubicSite} (h : lateral i < b) :
    0 < fraction b i ∧ fraction b i ≤ armRatio b i ∧ fraction b i ≤ 2 := by
  have a := radiusPos i
  have e : (0:ℝ) < b := by exact_mod_cast hb
  have g : 0 < gap b i := by linarith only [gapPos h]
  unfold fraction
  refine ⟨div_pos g (by positivity),?_,?_⟩
  · have k : gap b i / (b:ℝ) = 1 - (lateral i:ℝ)/b := by rw [gap,sub_div,div_self e.ne']
    rw [armRatio,← k, abs_of_pos (div_pos g e)]
    exact div_le_div_of_nonneg_left g.le e (by linarith)
  · rw [div_le_iff₀ (by positivity)]
    have z := (neg_le_abs _).trans (sideRadius i)
    unfold gap radius
    linarith

def gain (b : ℤ) (i : CubicSite) := greenDiff b i * radius i

theorem estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℤ}, 0 < b → ∀ {i : CubicSite}, lateral i < b →
      0 < gain b i ∧ gain b i ≤ C * fraction b i := by
  obtain ⟨C,a,t⟩ := sharp
  refine ⟨C,a,?_⟩
  intro b hb i hi
  have h := radiusPos i
  refine ⟨mul_pos (sub_pos.mpr (greenOrder hb i hi)) h,?_⟩
  refine (mul_le_mul_of_nonneg_right (t hb hi) h.le).trans ?_
  have u : 0 < (b:ℝ) := by exact_mod_cast hb
  unfold fraction
  exact le_of_eq (by field_simp)

theorem weighted (p : Sample) (j : CubicSite) (s : p.x.j = setup j) (b : p.x.b = lateral j) :
    Passage.beam p = ∑ i ∈ left p j, gain (lateral j) i * weight p j i := by
  rw [kernel p j s b]
  exact Finset.sum_congr rfl fun i _ => by
    rw [weight,gain,mul_assoc,mul_div_cancel₀ _ (radiusPos i).ne']

/-- Direct bound at all impacts, without the earlier load term. -/
theorem fullWidth :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Sample) (j : CubicSite), p.x.j = setup j → p.x.b = lateral j →
      |Passage.beam p| ≤ C * width p j := by
  obtain ⟨C,a,t⟩ := estimate
  refine ⟨C,a,?_⟩
  intro p j s b
  have hb : 0 < lateral j := b ▸ p.positiveImpact
  rw [weighted p j s b,width,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ i ∈ left p j, C * (armRatio (lateral j) i * |weight p j i|))
    (Finset.sum_le_sum ?_) ?_
  · intro i hi
    have l := (Finset.mem_filter.mp hi).2
    obtain ⟨u,v⟩ := t hb l
    rw [abs_mul,abs_of_pos u,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (v.trans
      (mul_le_mul_of_nonneg_left (fractionRange hb l).2.1 a.le)) (abs_nonneg _)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
      mul_nonneg a.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem vanishing {ι : Type} {F : Filter ι} {p : ι → Sample} {j : ι → CubicSite}
    (launch : ∀ᶠ k in F, (p k).x.j = setup (j k) ∧ (p k).x.b = lateral (j k))
    (thin : Tendsto (fun k => width (p k) (j k)) F (𝓝 0)) :
    Tendsto (fun k => Passage.beam (p k)) F (𝓝 0) := by
  obtain ⟨C,_,h⟩ := fullWidth
  have u := thin.const_mul C
  rw [mul_zero] at u
  apply squeeze_zero_norm' _ u
  filter_upwards [launch] with k hk
  rw [Real.norm_eq_abs]
  exact h _ _ hk.1 hk.2



def reflect : CubicSite → CubicSite := PulseGradient.across 0

theorem undoReflect : Function.Involutive reflect := PulseGradient.undo 0

theorem evenG (x : CubicSite) : c19SliceKernel (reflect x) = c19SliceKernel x := by
  rw [← c19_slice_kernel_swap 1 x]
  simp [c19SliceKernel,c19ShiftedSliceKernel,c19ShiftedSliceWave,c19ShiftedFrequencySlice,
    reflect,PulseGradient.across,c19SwapSite,c19AxisSwap,latticeSliceGreen,neg_mul,
    show (Equiv.swap (1:Fin 3) 2) 0 = 0 by decide]

theorem evenGain (b : ℤ) (x : CubicSite) : gain b (reflect x) = gain b x := by
  have m : mirror b (reflect x) = reflect (mirror b x) := by
    funext k;fin_cases k <;> simp [reflect,PulseGradient.across,mirror] <;> ring
  have r : latticeRadius (reflect x) = latticeRadius x := by
    have y : latticeRadius (reflect x)^2 = latticeRadius x^2 := by
      rw [normSq,normSq];simp [reflect,PulseGradient.across];ring
    nlinarith only [y,lattice_radius_nonnegative (reflect x),lattice_radius_nonnegative x]
  rw [gain,gain,greenDiff,greenDiff,m,evenG,evenG,radius,radius,r]

/-- Extend the response by zero outside the recorded domain. This avoids
    any symmetry assumption about the launch or the receiver positions. -/
def support (p : Sample) (j : CubicSite) :=
  left p j ∪ (left p j).image reflect

def live (p : Sample) (j i : CubicSite) :=
  if i ∈ left p j then weight p j i else 0

def paired (p : Sample) (j i : CubicSite) :=
  (live p j i + live p j (reflect i)) / 2

theorem retained {p : Sample} {j i : CubicSite} (h : i ∈ support p j) :
    lateral i < lateral j := by
  rcases Finset.mem_union.mp h with a|a
  · exact (Finset.mem_filter.mp a).2
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp a
  rw [reflect,PulseGradient.axis]
  exact (Finset.mem_filter.mp hk).2

theorem exchange (p : Sample) (j : CubicSite) (f : CubicSite → ℝ) :
    ∑ i ∈ support p j, f (reflect i) = ∑ i ∈ support p j, f i := by
  have h : (support p j).image reflect = support p j := by
    rw [support,Finset.image_union,Finset.image_image,
      show reflect ∘ reflect = id from funext undoReflect,
      Finset.image_id,Finset.union_comm]
  rw [← Finset.sum_image undoReflect.injective.injOn,h]

/-- Exact cancellation at opposite depths. All coefficients retain the
    incoming and outgoing normalizations and the complete finite history. -/
theorem response (p : Sample) (j : CubicSite) (s : p.x.j = setup j) (b : p.x.b = lateral j) :
    Passage.beam p = ∑ i ∈ support p j, gain (lateral j) i * paired p j i := by
  let f := fun i => gain (lateral j) i * live p j i
  have a : Passage.beam p = ∑ i ∈ support p j, f i := by
    rw [weighted p j s b]
    refine Eq.trans ?_ (Finset.sum_subset (s₁:=left p j) Finset.subset_union_left ?_)
    · exact Finset.sum_congr rfl fun i h => by simp [f,live,h]
    · intro i _ h
      simp [f,live,h]
  have k : (∑ i ∈ support p j, f (reflect i)) = Passage.beam p :=
    (exchange p j f).trans a.symm
  calc
    _ = ((∑ i ∈ support p j, f i) + (∑ i ∈ support p j, f (reflect i))) / 2 := by
      rw [k,← a];ring
    _ = _ := by
      rw [← Finset.sum_add_distrib,Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by unfold f paired; rw [evenGain];ring

/-- Only the positive part of the combined response can support an inward turn. -/
def inwardCapacity (p : Sample) (j : CubicSite) :=
  ∑ i ∈ support p j, fraction (lateral j) i * max (paired p j i) 0

theorem inwardBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Sample) (j : CubicSite), p.x.j = setup j → p.x.b = lateral j →
      Passage.beam p ≤ C * inwardCapacity p j := by
  obtain ⟨C,h,t⟩ := estimate
  refine ⟨C,h,?_⟩
  intro p j s b
  rw [response p j s b,inwardCapacity,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨v,u⟩ := t (show 0 < lateral j from b ▸ p.positiveImpact) (retained hi)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) v.le).trans
    (mul_le_mul_of_nonneg_right u (le_max_right _ _))

theorem necessary {ι : Type} {F : Filter ι} {p : ι → Sample} {j : ι → CubicSite}
    (launch : ∀ᶠ k in F, (p k).x.j = setup (j k) ∧ (p k).x.b = lateral (j k))
    {L : ℝ} (pos : 0 < L) (h : Tendsto (fun k => Passage.beam (p k)) F (𝓝 L)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in F, a < inwardCapacity (p k) (j k) := by
  obtain ⟨C,hc,t⟩ := inwardBound
  refine ⟨(L/2)/C,by positivity,?_⟩
  filter_upwards [launch,h.eventually (lt_mem_nhds (half_lt_self pos))] with k hk hpos
  rw [div_lt_iff₀ hc,mul_comm]
  exact hpos.trans_le (t _ _ hk.1 hk.2)

/-- A necessary condition for the actual measured ratio to be four.
    The matter average is independent. No optical limit is assumed in addition
    to the claimed ratio, and no absolute load or passage bound is required. -/
theorem fourRequires {ι : Type} {F : Filter ι} {p : ι → Sample} {j : ι → CubicSite}
    (mesh : ι → ℕ) (ω : ι → ℝ)
    (launch : ∀ᶠ k in F, (p k).x.j = setup (j k) ∧ (p k).x.b = lateral (j k))
    (align : ∀ᶠ k in F, Ranging.Aligned (p k) (mesh k))
    (sm : ∀ᶠ k in F, Passage.Smooth (p k).p)
    {A : ℝ} (pos : 0 < A)
    (matter : Tendsto (fun k => Passage.impulse (p k) (mesh k) / (p k).p.count) F (𝓝 A))
    (four : Tendsto (fun k => optical (p k) (ω k) / material (p k)) F (𝓝 4)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in F, a < inwardCapacity (p k) (j k) := by
  have u := Passage.calibration p mesh align sm matter
  have r : 0 < Real.sqrt 2 := by positivity
  have z := u.eventually (lt_mem_nhds (by positivity : 0 < (1/Real.sqrt 2) * (A/4)))
  have v := (four.mul u).const_mul (Real.sqrt 2)
  rw [show Real.sqrt 2 * (4 * (1 / Real.sqrt 2 * (A/4))) = A by field_simp] at v
  apply necessary launch pos
  apply v.congr'
  filter_upwards [align,z] with k h hk
  have t : material (p k) ≠ 0 := right_ne_zero_of_mul hk.ne'
  rw [show optical (p k) (ω k) / material (p k) *
       (Release.conversion (mesh k) * material (p k)) =
       Release.conversion (mesh k) * optical (p k) (ω k) by field_simp,
      Passage.opticalLaw _ h]
  field_simp

end LightDeflection.PulseArm

