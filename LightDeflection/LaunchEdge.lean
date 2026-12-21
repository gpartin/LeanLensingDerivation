import LightDeflection.Escape
noncomputable section
namespace LightDeflection.LaunchEdge
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

section Start
/- The source preparation puts a Maxwell wave on a finite set in vacuum,
with a separate axial history beyond the cut. Keep both time layers. -/
variable (r : Run) (s : ℝ)

def active := r.A.filter (fun i => depth i ≤ r.c)
def domain := reach r.A 1
def field := Carrier.amp (lit r s)
def stock (i : CubicSite) := Complex.normSq (field r s 0 i)
def energy (i : CubicSite) := Carrier.energy (lit r s) 0 i

theorem quietStart (i : CubicSite) (n : ℕ) (hn : n = 0 ∨ n = 1) :
    Escape.level (lit r 0 n) i < 1 := by
  by_cases h : ¬ depth i ≤ r.c
  · have e : same (lit r 0 n) (history 0 n) i := by
      rcases hn with rfl|rfl <;> simp [same,lit,packet,cross,evolve,Dynamic.join,h]
    rw [Escape.level,e.1,e.2]
    exact Escape.quiet n i
  · push Not at h
    have e : same (lit r 0 n) (prepared r.a r.e r.A n) i := by
      rcases hn with rfl|rfl <;> simp [same,lit,packet,cross,evolve,Dynamic.join,h,source]
    rw [Escape.level,e.1,e.2]
    have t : density ((beam r.a r.e n).chi i) = 361 := Wave.carrier_density (mode r.a) _
    have d : density ((prepared r.a r.e r.A n).chi i) = 361 := by
      by_cases u : i ∈ r.A
      · simpa only [prepared,u,ite_true] using t
      · norm_num [prepared,u,Dynamic.vacuum,density,Fin.sum_univ_three]
    rw [d]
    norm_num [prepared,density,max_lt_iff]

theorem seed (i : CubicSite) (n : ℕ) (hn : n = 0 ∨ n = 1) :
    field r s n i = if i ∈ active r then Carrier.amp (beam r.a r.e) n i else 0 := by
  by_cases hi : ¬ depth i ≤ r.c
  · rcases hn with rfl|rfl <;>
      simp [field,Carrier.amp,lit,packet,cross,evolve,Dynamic.join,hi,active,
        (gravityAxial s 0 i).1,(gravityAxial s 1 i).1]
  · push Not at hi
    rcases hn with rfl|rfl <;> by_cases z : i ∈ r.A <;>
      simp [field,Carrier.amp,lit,packet,cross,evolve,Dynamic.join,hi,active,z,
        source,prepared,Dynamic.vacuum]

theorem stockEq (i : CubicSite) :
    stock r s i = if i ∈ active r then r.a.amp^2 else 0 := by
  rw [stock,seed r s i 0 (.inl rfl)]
  split
  · exact Transport.constantModulus ..
  · simp

theorem fixed (i : CubicSite) :
    Complex.normSq (field r s 1 i) = stock r s i := by
  rw [stockEq,seed r s i 1 (.inr rfl)]
  split
  · exact Transport.constantModulus ..
  · simp

def bond (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * Modes.linkAt (field r s) 0 i (nb i d)

def kinetic (i : CubicSite) := (337/2:ℝ) * Complex.normSq (field r s 1 i - field r s 0 i)

def bulk (i : CubicSite) := kinetic r s i + ∑ d,
  if i ∈ active r ∧ nb i d ∈ active r then bond r s i d else 0

def edge (i : CubicSite) := ∑ d,
  if i ∈ active r ∧ nb i d ∈ active r then 0 else bond r s i d

theorem splitEnergy (i : CubicSite) : energy r s i = bulk r s i + edge r s i := by
  change kinetic r s i + ∑ d, bond r s i d = _
  rw [bulk,edge,add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  split <;> simp

theorem bondPos (i : CubicSite) (d : C19Neighbor) : 0 ≤ bond r s i d :=
  mul_nonneg (Transport.weightPos d) (Modes.linkPositive ..)

theorem bulkPos (i : CubicSite) : 0 ≤ bulk r s i := by
  exact add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
    (Finset.sum_nonneg fun d _ => by split; exact bondPos ..; exact le_rfl)

theorem edgePos (i : CubicSite) : 0 ≤ edge r s i := by
  exact Finset.sum_nonneg fun d _ => by split; exact le_rfl; exact bondPos ..

/-- Width in depth labels including the last two-label step to the edge.
The interval can be translated arbitrarily. -/
def fits (z L : ℝ) := ∀ i ∈ active r, 0 ≤ z - (depth i:ℝ) ∧ z - (depth i:ℝ) + 2 ≤ L

def lever (z : ℝ) (i : CubicSite) := (z - (depth i:ℝ)) * stock r s i

theorem cutCost (i : CubicSite) (h : back i ∉ active r) :
    stock r s i / 2 ≤ edge r s i := by
  unfold edge
  apply le_trans _ (Finset.single_le_sum (f:=fun d : C19Neighbor =>
    if i ∈ active r ∧ nb i d ∈ active r then 0 else bond r s i d)
    (fun d _ => by split; exact le_rfl; exact bondPos ..) (Finset.mem_univ 14))
  change stock r s i / 2 ≤ if i ∈ active r ∧ back i ∈ active r then 0 else _
  rw [ite_eq_right (fun k => h k.2)]
  have f := seed r s (back i) 0 (.inl rfl)
  have g := seed r s (back i) 1 (.inr rfl)
  rw [ite_eq_right h] at f g
  rw [bond,linkAt,Carrier.linkEnergy,show c19Weight 14 = 1 by norm_num [c19Weight]]
  simp only [← show back i = nb i 14 from rfl,zero_add,f,g,zero_sub,Complex.normSq_neg,fixed]
  unfold stock
  linarith

theorem leverStep {z L : ℝ} (h : fits r z L) (l : 0 ≤ L) (i : CubicSite) :
    2 * stock r s i ≤ lever r s z (back i) - lever r s z i + 2*L*edge r s i := by
  have k := mul_nonneg l (edgePos r s i)
  by_cases a : i ∈ active r
  · by_cases b : back i ∈ active r
    · unfold lever
      rw [retreat,Int.cast_sub,Int.cast_ofNat,stockEq,stockEq,ite_eq_left a,ite_eq_left b]
      linarith
    · have p := mul_le_mul_of_nonneg_right (h i a).2
        (show 0 ≤ stock r s i from Complex.normSq_nonneg _)
      have u : stock r s (back i) = 0 := by rw [stockEq,ite_eq_right b]
      unfold lever
      rw [u,mul_zero]
      linarith only [p,mul_le_mul_of_nonneg_left (cutCost r s i b) l]
  · have u : stock r s i = 0 := by rw [stockEq,ite_eq_right a]
    have v : 0 ≤ lever r s z (back i) := by
      by_cases b : back i ∈ active r
      · exact mul_nonneg (h _ b).1 (Complex.normSq_nonneg _)
      · rw [lever,stockEq,ite_eq_right b,mul_zero]
    unfold lever at v ⊢
    rw [u,mul_zero,mul_zero]
    linarith

def content := ∑ i ∈ domain r, stock r s i
def rim := ∑ i ∈ domain r, edge r s i
def interior := ∑ i ∈ domain r, bulk r s i
def total := ∑ i ∈ domain r, energy r s i

theorem energySum : total r s = interior r s + rim r s := by
  simp only [total,splitEnergy,Finset.sum_add_distrib,interior,rim]

theorem boundary {z L : ℝ} (h : fits r z L) (l : 0 ≤ L) :
    content r s ≤ L * rim r s := by
  have off (i) (g : i ∉ r.A) : lever r s z i = 0 := by
    simp [lever,stockEq,active,g]
  have t : (∑ i ∈ domain r, lever r s z (back i)) = ∑ i ∈ domain r, lever r s z i :=
    fullShift _ r.A _ off (Finset.Subset.refl _) 14
  have k := Finset.sum_le_sum (s:=domain r) (fun i _ => leverStep r s h l i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,t,← Finset.mul_sum] at k
  unfold content rim
  linarith

def widthPhase (e : ℝ) := 2*|e| + |Wave.phaseStep Dynamic.direction e|

theorem chord (a : Launch) (x y : ℝ) :
    Complex.normSq (Wave.carrier (mode a) x 0 - Wave.carrier (mode a) y 0) ≤
      a.amp^2 * (x-y)^2 := by
  have eq : Complex.normSq (Wave.carrier (mode a) x 0 - Wave.carrier (mode a) y 0) =
      a.amp^2 * (2*(1-Real.cos (x-y))) := by
    simp [Complex.normSq_apply,Wave.carrier,Wave.profile,Wave.tangent,mode,Real.cos_sub]
    linear_combination a.amp^2 * Real.sin_sq_add_cos_sq x + a.amp^2 * Real.sin_sq_add_cos_sq y
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have t := Real.cos_two_mul_eq_one_sub ((x-y)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at t
  have p := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=(x-y)/2)) 2
  rw [sq_abs,sq_abs] at p
  linarith

theorem advanceAngle (e : ℝ) (i : CubicSite) :
    waveAngle e 1 i = waveAngle e 0 i - Wave.phaseStep Dynamic.direction e := by
  simp [waveAngle]

theorem axisBound (d : C19Neighbor) : |alongAxis d| ≤ 2 ∧ |forward d| ≤ 2 := by
  obtain ⟨u,v,_⟩ := bounds d
  have a : |alongAxis d| ≤ 2 := by
    rw [alongAxis,rise,abs_le]
    constructor
    · exact_mod_cast u
    · exact_mod_cast v
  exact ⟨a,by rw [forward,abs_neg]; simpa only [alongAxis,rise,Int.cast_add] using a⟩

theorem changeBound (i j : CubicSite) (hi : i ∈ active r) (hj : j ∈ active r)
    (near : |waveAngle r.e 0 i - waveAngle r.e 0 j| ≤ 2*|r.e|) :
    Complex.normSq (field r s 1 i - field r s 0 j) ≤
      stock r s i * widthPhase r.e ^ 2 := by
  rw [stockEq,seed _ _ _ 1 (.inr rfl),seed _ _ _ 0 (.inl rfl),ite_eq_left hi,ite_eq_left hj,ite_eq_left hi]
  apply (chord r.a (waveAngle r.e 1 i) (waveAngle r.e 0 j)).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [advanceAngle,sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add_left near _)

theorem nearBond (i : CubicSite) (d : C19Neighbor) :
    |waveAngle r.e 0 i - waveAngle r.e 0 (nb i d)| ≤ 2*|r.e| := by
  rw [angleDiff,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (axisBound d).2 (abs_nonneg _)

theorem insideBound (i : CubicSite) (d : C19Neighbor) (hi : i ∈ active r)
    (hj : nb i d ∈ active r) :
    bond r s i d ≤ c19Weight d * (stock r s i * widthPhase r.e ^ 2 / 2) := by
  have p := changeBound r s i _ hi hj (nearBond r i d)
  have q := changeBound r s _ i hj hi (by rw [abs_sub_comm]; exact nearBond r i d)
  have e : stock r s (nb i d) = stock r s i := by rw [stockEq,stockEq,ite_eq_left hj,ite_eq_left hi]
  rw [e] at q
  unfold bond linkAt Carrier.linkEnergy
  rw [zero_add,show Complex.normSq (field r s 0 (nb i d) - field r s 1 i) =
      Complex.normSq (field r s 1 i - field r s 0 (nb i d)) by rw [← neg_sub,Complex.normSq_neg]]
  apply mul_le_mul_of_nonneg_left _ (Transport.weightPos _)
  linarith only [p,q]

theorem bulkBound (i : CubicSite) :
    bulk r s i ≤ (181 * widthPhase r.e ^ 2) * stock r s i := by
  by_cases hi : i ∈ active r
  · have l (d : C19Neighbor) : (if i ∈ active r ∧ nb i d ∈ active r then bond r s i d else 0) ≤
        c19Weight d * (stock r s i * widthPhase r.e ^ 2 / 2) := by
      split
      next h => exact insideBound r s i d h.1 h.2
      · exact mul_nonneg (Transport.weightPos _) (div_nonneg
          (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)) (by norm_num))
    have t := Finset.sum_le_sum (s:=Finset.univ) (fun d _ => l d)
    rw [← Finset.sum_mul,Carrier.total] at t
    have k := changeBound r s i i hi hi (by rw [sub_self,abs_zero]; positivity)
    unfold bulk kinetic
    linarith only [t,k,mul_nonneg (show 0 ≤ stock r s i from Complex.normSq_nonneg _)
      (sq_nonneg (widthPhase r.e))]
  · simp [bulk,kinetic,hi,stockEq,seed r s i 1 (.inr rfl),seed r s i 0 (.inl rfl)]

theorem insideSum :
    interior r s ≤ (181 * widthPhase r.e ^ 2) * content r s := by
  rw [content,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => bulkBound r s i

/-- Route B momentum on the full launch support, including its neighbors. -/
def impulse := Modes.projection alongAxis (domain r) (field r s 0) (field r s 1)

theorem diagonal (u v x y : ℂ) (h : Complex.normSq v = Complex.normSq u)
    (k : Complex.normSq y = Complex.normSq x) :
    dotR u y - dotR v x = -2 * Modes.imbalance u v x y := by
  simp [Modes.imbalance,dotR,Complex.normSq_apply,Complex.mul_re] at h k ⊢
  linarith

theorem idle (i : CubicSite) (h : i ∉ active r) :
    field r s 0 i = 0 ∧ field r s 1 i = 0 := by
  simp only [seed r s i 0 (.inl rfl),seed r s i 1 (.inr rfl),ite_eq_right h,and_self]

theorem routeBound (i : CubicSite) (d : C19Neighbor) :
    |beamWeight alongAxis d * bracket (field r s 0) (field r s 1) i d| ≤
      if i ∈ active r ∧ nb i d ∈ active r then bond r s i d else 0 := by
  split
  · rw [bracket,diagonal _ _ _ _ (fixed r s i) (fixed r s (nb i d)),
      beamWeight,abs_mul,abs_div,abs_mul,abs_of_nonneg (Transport.weightPos d),abs_mul,
      abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have u := mul_le_mul_of_nonneg_right (axisBound d).1 (Transport.weightPos d)
    have t := squareBound (field r s 0 i) (field r s 1 i)
      (field r s 0 (nb i d)) (field r s 1 (nb i d))
    unfold bond linkAt
    rw [zero_add]
    linarith only [mul_le_mul u t (abs_nonneg _) (by linarith [Transport.weightPos d])]
  next h =>
    rcases not_and_or.mp h with e|e
    · obtain ⟨p,q⟩ := idle r s i e
      simp [bracket,p,q,dotR]
    · obtain ⟨p,q⟩ := idle r s (nb i d) e
      simp [bracket,p,q,dotR]

theorem directed : |impulse r s| ≤ interior r s := by
  unfold impulse Modes.projection
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum (fun d _ => routeBound r s i d))
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))

theorem nonempty (h : (active r).Nonempty) : 0 < content r s := by
  obtain ⟨i,hi⟩ := h
  have u : i ∈ domain r := Finset.mem_union_left _ (Finset.mem_filter.mp hi).1
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=stock r s)
    (fun _ _ => Complex.normSq_nonneg _) u)
  rw [stockEq,ite_eq_left hi]
  exact sq_pos_of_ne_zero r.a.lit

theorem bound {z L : ℝ} (h : fits r z L) (l : 0 ≤ L) :
    interior r s ≤ 181 * widthPhase r.e ^ 2 * L * total r s := by
  have e : rim r s ≤ total r s := by
    rw [energySum]
    exact le_add_of_nonneg_left (abs_nonneg _ |>.trans (directed r s))
  rw [mul_assoc _ L]
  exact (insideSum r s).trans (mul_le_mul_of_nonneg_left ((boundary r s h l).trans
    (mul_le_mul_of_nonneg_left e l)) (by positivity))

theorem positive {z L : ℝ} (h : fits r z L) (l : 0 ≤ L) (a : (active r).Nonempty) :
    0 < total r s := by
  have t := (nonempty r s a).trans_le (boundary r s h l)
  have u : 0 < rim r s := pos_of_mul_pos_right t l
  rw [energySum]
  exact add_pos_of_nonneg_of_pos ((abs_nonneg _).trans (directed r s)) u

theorem temporal :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ e : ℝ in 𝓝 0, widthPhase e ≤ C * |e| := by
  obtain ⟨c,p,h⟩ := (Wave.phase_derivative Dynamic.direction).isBigO_sub.exists_pos
  refine ⟨2+c,by positivity,?_⟩
  have z : Wave.phaseStep Dynamic.direction 0 = 0 := by simp [Wave.phaseStep]
  filter_upwards [h.bound] with e u
  simp only [z,sub_zero,Real.norm_eq_abs] at u
  rw [widthPhase,add_mul]
  exact add_le_add_right u _

variable {ι : Type} {F : Filter ι} {R : ι → Run} {Z L : ι → ℝ}

/-- The bound vanishes whenever the number of layers times the square
of the phase increment vanishes. This includes fixed physical width. -/
theorem smallPhase (e : Tendsto (fun n => (R n).e) F (𝓝 0))
    (l : ∀ᶠ n in F, 0 ≤ L n)
    (b : Tendsto (fun n => (R n).e^2 * L n) F (𝓝 0)) :
    Tendsto (fun n => 181 * widthPhase (R n).e ^ 2 * L n) F (𝓝 0) := by
  obtain ⟨c,_,h⟩ := temporal
  have t := b.const_mul (181*c^2)
  rw [mul_zero] at t
  refine squeeze_zero' ?_ ?_ t
  · filter_upwards [l] with n hn
    exact mul_nonneg (by positivity) hn
  · filter_upwards [l,e.eventually h] with n hn u
    have v := pow_le_pow_left₀ (show 0 ≤ widthPhase (R n).e by unfold widthPhase; positivity) u 2
    rw [mul_pow,sq_abs] at v
    linarith only [mul_le_mul_of_nonneg_right v hn]

theorem shares (sigma : ι → ℝ) (h : ∀ᶠ n in F, fits (R n) (Z n) (L n))
    (a : ∀ᶠ n in F, (active (R n)).Nonempty)
    (e : Tendsto (fun n => (R n).e) F (𝓝 0)) (l : ∀ᶠ n in F, 0 ≤ L n)
    (b : Tendsto (fun n => (R n).e^2 * L n) F (𝓝 0)) :
    Tendsto (fun n => rim (R n) (sigma n) / total (R n) (sigma n)) F (𝓝 1) ∧
    Tendsto (fun n => impulse (R n) (sigma n) / total (R n) (sigma n)) F (𝓝 0) := by
  have t : Tendsto (fun n => interior (R n) (sigma n) / total (R n) (sigma n)) F (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (smallPhase e l b)
    · filter_upwards [h,l,a] with n u v w
      exact div_nonneg ((abs_nonneg _).trans (directed _ _)) (positive _ _ u v w).le
    · filter_upwards [h,l,a] with n u v w
      exact (div_le_iff₀ (positive _ _ u v w)).mpr (bound _ _ u v)
  constructor
  · have u := t.const_sub 1
    rw [sub_zero] at u
    apply u.congr'
    filter_upwards [h,l,a] with n x y z
    have p := positive _ (sigma n) x y z
    field_simp
    linarith only [energySum (R n) (sigma n)]
  · apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ t
    filter_upwards [h,l,a] with n x y z
    have p := positive _ (sigma n) x y z
    rw [Function.comp_apply,abs_div,abs_of_pos p]
    exact div_le_div_of_nonneg_right (directed _ _) p.le

/-- With a nonzero physical wavelength and a bounded physical length,
the sharper edge dominates independently of amplitude scaling. -/
theorem fixedScale (sigma : ι → ℝ) (h : ∀ᶠ n in F, fits (R n) (Z n) (L n))
    (a : ∀ᶠ n in F, (active (R n)).Nonempty)
    (l : ∀ᶠ n in F, 0 ≤ L n) {mesh : ι → ℝ} (scale : Tendsto mesh F (𝓝 0))
    {k w : ℝ} (pos : ∀ᶠ n in F, 0 < mesh n)
    (freq : Tendsto (fun n => (R n).e / mesh n) F (𝓝 k))
    (length : Tendsto (fun n => mesh n * L n) F (𝓝 w)) :
    Tendsto (fun n => rim (R n) (sigma n) / total (R n) (sigma n)) F (𝓝 1) ∧
    Tendsto (fun n => impulse (R n) (sigma n) / total (R n) (sigma n)) F (𝓝 0) := by
  have u := freq.mul scale
  rw [mul_zero] at u
  have e : Tendsto (fun n => (R n).e) F (𝓝 0) := by
    apply u.congr'
    filter_upwards [pos] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  refine shares sigma h a e l ?_
  have v := (e.mul freq).mul length
  rw [zero_mul,zero_mul] at v
  apply v.congr'
  filter_upwards [pos] with n hn
  field_simp

end Start

/- Apply the Route B summation identities to general supports and phase
increments. The original fixed tandem is recovered by substitution. -/
section Propagation
variable (b : Run) (s : ℝ) (a : Axis)

def cone (b : Run) (n : ℕ) := reach b.A (n+1)

def transport (n : ℕ) := projection a (cone b n) (field b s n) (field b s (n+1))

theorem expandAt (n m : ℕ) (le : n ≤ m) :
    transport b s a n = projection a (cone b m) (field b s n) (field b s (n+1)) := by
  apply Finset.sum_subset (reachMono (b.A) (show n+1 ≤ m+1 by omega))
  intro i _ hi
  have z := Carrier.silent b s (N:=n+1) hi n (by omega)
  simp [bracket,field,z.1,z.2,dotR]

theorem spring (n : ℕ) :
    let x := field b s (n+1)
    projection a (cone b (n+1)) x (fun i => bonds i x) = 0 := by
  dsimp only
  rw [projection,Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  simp only [← Finset.mul_sum,bracket,springBracket,shearInside]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro e _
  split
  · rfl
  next h =>
    have u := Carrier.silent b s (N:=n+1) (smaller h) (n+1) le_rfl
    have v := Carrier.silent b s (N:=n+1) (around h d) (n+1) le_rfl
    simp [shear,field,u.1,v.1,dotR]

def push (n : ℕ) :=
  Wave.tick^2 * projection a (cone b (n+1)) (field b s (n+1))
    (Carrier.forcing (lit b s (n+1)))

theorem update (n : ℕ) :
    transport b s a (n+1) - transport b s a n = push b s a n := by
  have st (i) : field b s (n+2) i =
      2*field b s (n+1) i - field b s n i + OpticalReflection.drive b s n i :=
    OpticalReflection.evolveStep b s i n
  have e : transport b s a (n+1) - transport b s a n =
      projection a (cone b (n+1)) (field b s (n+1)) (OpticalReflection.drive b s n) := by
    rw [expandAt b s a n (n+1) (by omega),transport,projection,projection,projection]
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    simp only [bracket,st]
    simp [dotR,Complex.mul_re]
    ring
  rw [e,push]
  have z := spring b s a n
  dsimp only at z
  conv_rhs => arg 2; rw [← add_zero (projection _ _ _ _),← mul_zero (2:ℝ),← z]
  simp only [projection,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  change beamWeight a d * bracket (field b s (n+1)) (fun l => (Wave.tick:ℂ)^2 *
    (Carrier.forcing (lit b s (n+1)) l + 2*bonds l (field b s (n+1)))) i d = _
  rw [bracketUpdate]
  ring

theorem projectHalf (n m : ℕ) (le : n ≤ m) :
    (∑ i ∈ cone b m, ∑ d, halfMotion a (field b s n) (field b s (n+1)) i d) =
      transport b s a n := by
  let x := field b s n
  let y := field b s (n+1)
  let g := fun i => (Complex.normSq (y i) - Complex.normSq (x i))/2
  have off (i) (hi : i ∉ reach (b.A) n) : g i = 0 := by
    have a := Carrier.silent b s (N:=n) hi n le_rfl
    simp [g,x,y,field,a.1,a.2]
  have sub : expand (reach (b.A) n) ⊆ reach (b.A) (m+1) :=
    reachMono _ (show n+1 ≤ m+1 by omega)
  rw [expandAt b s a n m le,projection,Finset.sum_comm,Finset.sum_comm (s:=cone b m)]
  apply Finset.sum_congr rfl
  intro d _
  have z : (∑ i ∈ cone b m, beamWeight a d * (g (nb i d) - g i)) = 0 := by
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,fullShift g _ (cone b m) off sub,sub_self,mul_zero]
  conv_rhs => rw [← sub_zero (∑ i ∈ cone b m, beamWeight a d *
    bracket (field b s n) (field b s (n+1)) i d),← z]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [halfMotion,Modes.imbalance,beamWeight,bracket,g,x,y,dotR,Complex.normSq_apply,Complex.mul_re]
  ring

theorem projectLinks (n : ℕ) :
    (∑ i ∈ cone b (n+1), ∑ d, -(a d * Carrier.flow (lit b s) n i d)/2) =
      transport b s a n + transport b s a (n+1) := by
  rw [← projectHalf b s a n (n+1) (by omega),← projectHalf b s a (n+1) (n+1) le_rfl,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Carrier.flow,squareCurrent,halfMotion,field]
  ring

variable (r : Coordinate)

def centroid (n : ℕ) :=
  ∑ i ∈ cone b n, r i * Carrier.energy (lit b s) n i

def supply (n : ℕ) :=
  ∑ i ∈ cone b (n+1), r i * Carrier.exchange (lit b s) n i

theorem flowLaw (h : measures r a) (n : ℕ) :
    (∑ i ∈ cone b (n+1), r i * ∑ d, Carrier.flow (lit b s) n i d) =
      transport b s a n + transport b s a (n+1) := by
  let F : Flyby.Bond := Carrier.flow (lit b s) n
  let w : Flyby.Bond := fun i d => (r i + r (nb i d))/2
  let D := cone b (n+1)
  have even : evenBond w := by
    intro i d
    simp only [w,reverseSite,add_comm]
  have rev : ∀ i d, F (nb i d) (c19Reverse d) = -F i d := Carrier.reverse _ _
  have z := bondInterior rev even D
  rw [Dynamic.interior,Finset.sum_filter,Finset.sum_product] at z
  rw [← projectLinks]
  refine Eq.trans ?_ (show (∑ i ∈ D, ∑ d, -(a d * F i d)/2) +
    (∑ i ∈ D, ∑ d, if nb i d ∈ D then w i d * F i d else 0) =
    (∑ i ∈ D, ∑ d, -(a d * F i d)/2) by rw [z,add_zero])
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  change r i * F i d = _
  split
  · rw [← h i d]
    unfold w
    ring
  next hn =>
    have off : F (nb i d) (c19Reverse d) = 0 :=
      Carrier.offFlow b s (N:=n+1) hn (Nat.lt_succ_self n) _
    rw [rev,neg_eq_zero] at off
    simp [off]

theorem move (h : measures r a) (n : ℕ) :
    centroid b s r (n+1) - centroid b s r n =
    supply b s r n + (transport b s a n + transport b s a (n+1)) := by
  have wide : centroid b s r n =
      ∑ i ∈ cone b (n+1), r i * Carrier.energy (lit b s) n i := by
    apply Finset.sum_subset (reachMono (b.A) (show n+1 ≤ n+2 by omega))
    intro i _ hi
    rw [Carrier.offEnergy b s hi,mul_zero]
  rw [wide,centroid,supply,← flowLaw b s a r h,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have free : Stage1.FreelyEvolves Wave.tick (lit b s) := launched _ _ _ _ _
  rw [← mul_sub,Carrier.balance free,mul_add]

theorem startForce (i : CubicSite) : Carrier.forcing (lit b s 1) i = 0 := by
  let q := lit b s 1
  have empty (j : CubicSite) (h : depth j ≤ b.c) : q.psi j = c3Zero := by
    simp [q,lit,packet,cross,evolve,Dynamic.join,source,prepared,h]
    rfl
  have flat : W q = 0 := by
    funext j
    by_cases h : depth j ≤ b.c
    · funext k
      fin_cases k <;> simp [W,wedge,empty j h,c3Zero]
    · have e : axial q j := by
        simpa [Dynamic.axial,q,lit,packet,cross,evolve,Dynamic.join,h] using gravityAxial s 1 j
      exact axialArea e
  by_cases hi : depth i ≤ b.c
  · apply Carrier.vacuum _ _ (empty _ hi)
    by_cases ha : i ∈ b.A
    · simp only [q,lit,packet,cross,evolve,Dynamic.join,source,prepared,hi,ha,beam,ite_true]
      exact Wave.carrier_density (mode b.a) _
    · norm_num [q,lit,packet,cross,evolve,Dynamic.join,source,prepared,hi,ha,
        Dynamic.vacuum,density,Fin.sum_univ_three,Complex.normSq_apply]
  · have hz : q.chi i 0 = 0 := by
      simpa [q,lit,packet,cross,evolve,Dynamic.join,hi] using (gravityAxial s 1 i).1
    change Carrier.forcing q i = _
    simp [Carrier.forcing,flat,onC,hz,adj,lap,scalarC19Laplacian]

theorem initialStep (h : measures r a) :
    centroid b s r 1 - centroid b s r 0 = 2 * transport b s a 0 := by
  have p : push b s a 0 = 0 := by simp [push,projection,bracket,startForce,dotR]
  have t : supply b s r 0 = 0 := by simp [supply,Carrier.exchange,startForce,dotR]
  have e := update b s a 0
  rw [move b s a r h,t]
  linarith

theorem carried (n : ℕ) :
    transport b s a n = transport b s a 0 + ∑ m ∈ Finset.range n, push b s a m := by
  simp_rw [← update]
  rw [Finset.sum_range_sub]
  ring

def correction (N : ℕ) :=
  ∑ n ∈ Finset.range N, (supply b s r n + push b s a n +
    2 * ∑ m ∈ Finset.range n, push b s a m)

theorem displacement (h : measures r a) (N : ℕ) :
    centroid b s r N - centroid b s r 0 =
      (N:ℝ)*(2*transport b s a 0) + correction b s a r N := by
  rw [← Finset.sum_range_sub (centroid b s r),correction,
    show (N:ℝ)*(2*transport b s a 0) = ∑ _n ∈ Finset.range N, 2*transport b s a 0
      by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul],← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [move b s a r h n]
  linarith only [update b s a n,carried b s a n]

end Propagation

/-- This is a first moment normalized by the incident energy, without
renormalizing to a possibly smaller surviving signal. -/
def rate (b : Run) (s : ℝ) (r : Coordinate) (N : ℕ) :=
  (centroid b s r N - centroid b s r 0) / ((N:ℝ)*total b s)

theorem firstRate (b : Run) (s : ℝ) (j : CubicSite) :
    rate b s (ahead j) 1 = 2 * (impulse b s / total b s) := by
  rw [rate,initialStep b s alongAxis (ahead j) (measureAhead j),Nat.cast_one,one_mul,
    ← mul_div_assoc]
  rfl

theorem wholeRate (b : Run) (s : ℝ) (j : CubicSite) (N : ℕ) (h : 0 < N) :
    rate b s (ahead j) N -
      correction b s alongAxis (ahead j) N / ((N:ℝ)*total b s) =
      2 * (impulse b s / total b s) := by
  rw [rate,displacement b s alongAxis (ahead j) (measureAhead j),add_div,
    add_sub_cancel_right,mul_div_mul_left _ _ (by positivity : (N:ℝ) ≠ 0),← mul_div_assoc]
  rfl

theorem sameTotal (b : Run) (s : ℝ) :
    (∑ i ∈ cone b 1, Carrier.energy (lit b s) 1 i) = total b s := by
  have m : measures (fun _ => 1) (fun _ => 0) := fun i d => sub_self 1
  have h := initialStep b s _ _ m
  simp only [centroid,one_mul,transport,projection,beamWeight,zero_mul,zero_div,
    Finset.sum_const_zero,mul_zero,sub_eq_zero] at h
  exact h

theorem launchLimit {ι : Type} {F : Filter ι} {R : ι → Run} {Z L : ι → ℝ}
    (sigma : ι → ℝ) (h : ∀ᶠ n in F, fits (R n) (Z n) (L n))
    (a : ∀ᶠ n in F, (active (R n)).Nonempty)
    (l : ∀ᶠ n in F, 0 ≤ L n) {mesh : ι → ℝ} (scale : Tendsto mesh F (𝓝 0))
    {k w : ℝ} (pos : ∀ᶠ n in F, 0 < mesh n)
    (freq : Tendsto (fun n => (R n).e / mesh n) F (𝓝 k))
    (length : Tendsto (fun n => mesh n * L n) F (𝓝 w))
    (j : ι → CubicSite) (N : ι → ℕ) (duration : ∀ᶠ n in F, 0 < N n) :
    Tendsto (fun n => rate (R n) (sigma n) (ahead (j n)) 1) F (𝓝 0) ∧
    Tendsto (fun n => rate (R n) (sigma n) (ahead (j n)) (N n) -
      correction (R n) (sigma n) alongAxis (ahead (j n)) (N n) /
        ((N n:ℝ)*total (R n) (sigma n))) F (𝓝 0) := by
  have u := (fixedScale sigma h a l scale pos freq length).2.const_mul 2
  rw [mul_zero] at u
  constructor
  · exact u.congr fun n => (firstRate _ _ _).symm
  · apply u.congr'
    filter_upwards [duration] with n hn
    exact (wholeRate _ _ _ _ hn).symm

end LightDeflection.LaunchEdge
