import LightDeflection.DirectTurn
import LightDeflection.Phase
noncomputable section
namespace LightDeflection.SignedCoefficient
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Joint
open LightDeflection.Dynamic.Flyby.Modes (setup)
open LightDeflection.PulseDistance (left coeff)
set_option maxHeartbeats 800000

/-- z is absolute axial depth in units of the impact. -/
def arc (z : ℝ) := z / LightDeflection.dist 1 z

theorem gradient (z : ℝ) : HasDerivAt arc (1 / LightDeflection.dist 1 z ^ 3) z := by
  have p := dist_pos (by norm_num : (0:ℝ) < 1) z
  have d : HasDerivAt (LightDeflection.dist 1) (z / LightDeflection.dist 1 z) z := by
    convert (((hasDerivAt_id' z).pow 2).const_add ((1:ℝ)^2)).sqrt
      (show (1:ℝ)^2+z^2 ≠ 0 by positivity) using 1
    · rfl
    simp [LightDeflection.dist,Pi.pow_apply]
    ring
  convert (hasDerivAt_id' z).div d p.ne' using 1
  all_goals try rfl
  field_simp
  nlinarith [dist_sq 1 z]

def step (b : ℝ) (k : ℕ) := arc (((k:ℝ)+1)/b) - arc (k/b)

theorem cell {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∃ z : ℝ, (k:ℝ)/b < z ∧ z < ((k:ℝ)+1)/b ∧
      step b k = 1 / (b * LightDeflection.dist 1 z ^ 3) := by
  have lt : (k:ℝ)/b < ((k:ℝ)+1)/b := (div_lt_div_iff_of_pos_right hb).mpr (by linarith)
  obtain ⟨z,⟨l,h⟩,e⟩ := exists_hasDerivAt_eq_slope arc
    (fun z => 1 / LightDeflection.dist 1 z ^ 3) lt
    (fun z _ => (gradient z).continuousAt.continuousWithinAt) (fun z _ => gradient z)
  refine ⟨z,l,h,?_⟩
  have d := dist_pos (by norm_num : (0:ℝ) < 1) z
  rw [show ((k:ℝ)+1)/b-k/b=1/b by ring] at e
  rw [step]
  field_simp at e ⊢
  linarith


theorem stepPos {b : ℝ} (hb : 0 < b) (k : ℕ) : 0 < step b k := by
  obtain ⟨z,_,_,e⟩ := cell hb k
  rw [e]
  have := dist_pos (by norm_num : (0:ℝ) < 1) z
  positivity

theorem decreasing {b : ℝ} (hb : 0 < b) (k : ℕ) : step b (k+1) ≤ step b k := by
  obtain ⟨z,l,h,e⟩ := cell hb k
  obtain ⟨w,t,_,f⟩ := cell hb (k+1)
  rw [e,f]
  push_cast at t
  have dz := dist_pos (by norm_num : (0:ℝ) < 1) z
  have zz := (div_nonneg (Nat.cast_nonneg k) hb.le).trans l.le
  refine one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dz.le ?_ 3) hb.le)
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ zz (h.trans t).le 2))

theorem abel (w x : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, w k * x k) =
    w N * (∑ k ∈ Finset.range N, x k) +
      ∑ k ∈ Finset.range N, (w k - w (k+1)) * (∑ l ∈ Finset.range (k+1), x l) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ (f:=fun k =>
      (w k - w (k+1)) * (∑ l ∈ Finset.range (k+1), x l))]
    rw [Finset.sum_range_succ x]
    ring

theorem weightSum (b : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, step b k = arc (N/b) := by
  have e := Finset.sum_range_sub (fun k : ℕ => arc (k/b)) N
  simpa [step,show arc 0 = 0 by simp [arc]] using e

/-- A bound on the running signed excess. Arbitrary reversals are allowed. -/
theorem bound {b : ℝ} (hb : 0 < b) (x : ℕ → ℝ) (N : ℕ) {E : ℝ} (e : 0 ≤ E)
    (h : ∀ m ≤ N, (∑ k ∈ Finset.range m, x k) ≤ E) :
    (∑ k ∈ Finset.range N, step b k * x k) ≤ E / b := by
  have t := Finset.sum_range_sub (fun i => -step b i) N
  simp only [sub_neg_eq_add,neg_add_eq_sub] at t
  have s : step b 0 ≤ 1 / b := by
    obtain ⟨z,_,_,f⟩ := cell hb 0
    have r := dist_pos (by norm_num : (0:ℝ) < 1) z
    have u : 1 ≤ LightDeflection.dist 1 z := by nlinarith [dist_sq 1 z]
    rw [f]
    exact one_div_le_one_div_of_le hb (le_mul_of_one_le_right hb.le (one_le_pow₀ u))
  rw [abel]
  calc
    _ ≤ step b N * E + ∑ k ∈ Finset.range N, (step b k - step b (k+1))*E := by
      refine add_le_add (mul_le_mul_of_nonneg_left (h N le_rfl) (stepPos hb N).le)
        (Finset.sum_le_sum fun k hk => ?_)
      exact mul_le_mul_of_nonneg_left (h _ (Finset.mem_range.mp hk)) (sub_nonneg.mpr (decreasing hb k))
    _ = step b 0 * E := by rw [← Finset.sum_mul,t]; ring
    _ ≤ E / b := by simpa only [div_mul_eq_mul_div,one_mul] using mul_le_mul_of_nonneg_right s e

/-- Fold the two directions at the source. Each point's exact C19 contrast
is retained, including near the pole. Factoring out the cell integral of
the transverse inverse-radius gradient puts no constraint on the ray. -/
def response (p : Sample) (j : CubicSite) (k : ℕ) : ℝ :=
  (∑ i ∈ left p j, if (depth i).natAbs = k then
    greenDiff (lateral j) i * coeff p j i else 0) / step p.x.b k

def covers (p : Sample) (j : CubicSite) (N : ℕ) :=
  ∀ i ∈ left p j, (depth i).natAbs < N

theorem exactBeam (p : Sample) (j : CubicSite)
    (run : p.x.j = setup j) (side : p.x.b = lateral j)
    {N : ℕ} (all : covers p j N) :
    Passage.beam p = ∑ k ∈ Finset.range N, step p.x.b k * response p j k := by
  have b : 0 < (p.x.b:ℝ) := by exact_mod_cast p.positiveImpact
  rw [PulseDistance.kernel p j run side]
  simp only [response,mul_div_cancel₀ _ (stepPos b _).ne']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr (all i hi))]

theorem farArc : Tendsto arc atTop (𝓝 1) := by
  have h := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).add_const 1
  have q := (tendsto_const_nhds (x:=(1:ℝ))).div h.sqrt (by norm_num)
  norm_num at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change 1 / Real.sqrt ((x^2)⁻¹+1) = arc x
  have e : (x^2)⁻¹+1 = (1^2+x^2)/x^2 := by field_simp
  rw [e,Real.sqrt_div (by positivity),Real.sqrt_sq hx.le]
  unfold arc LightDeflection.dist
  field_simp

/-- No angle in the hypothesis. A one-sided constraint on the total
response in each centered slab gives a one-sided constraint on the turn. -/
theorem slab (p : Sample) (j : CubicSite)
    (run : p.x.j = setup j) (side : p.x.b = lateral j)
    {N : ℕ} (all : covers p j N) (s G E : ℝ) (e : 0 ≤ E)
    (h : ∀ m ≤ N, s * ((∑ k ∈ Finset.range m, response p j k) - m * G) ≤ E) :
    s * (Passage.beam p - arc (N / (p.x.b:ℝ)) * G) ≤ E / p.x.b := by
  have b : 0 < (p.x.b:ℝ) := by exact_mod_cast p.positiveImpact
  have t := bound b (fun k => s * (response p j k - G)) N e (by
    intro m hm
    simpa only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul] using h m hm)
  rw [exactBeam p j run side all,← weightSum,Finset.sum_mul,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  convert t using 1
  apply Finset.sum_congr rfl
  intro k _
  ring

section Limits
variable {ι : Type} {F : Filter ι} {p : ι → Sample} {j : ι → CubicSite}
    {N mesh : ι → ℕ} {E : ι → ℝ}
    (shot : ∀ᶠ i in F, (p i).x.j = setup (j i) ∧ (p i).x.b = lateral (j i) ∧
      covers (p i) (j i) (N i))
    (far : Tendsto (fun i => (N i:ℝ) / (p i).x.b) F atTop)
    (small : Tendsto (fun i => E i / (p i).x.b) F (𝓝 0))
    (align : ∀ᶠ i in F, Ranging.Aligned (p i) (mesh i))
    (sm : ∀ᶠ i in F, Passage.Smooth (p i).p)
    {A : ℝ} (pos : 0 < A)
    (mass : Tendsto (fun i => Passage.timed (p i) (mesh i)) F (𝓝 A))

include shot far small in
theorem accumulated {G : ι → ℝ} {g : ℝ} (lim : Tendsto G F (𝓝 g))
    (h : ∀ᶠ i in F, ∀ m ≤ N i,
      |(∑ k ∈ Finset.range m, response (p i) (j i) k) - m * G i| ≤ E i) :
    Tendsto (fun i => Passage.beam (p i)) F (𝓝 g) := by
  have a := (farArc.comp far).mul lim
  rw [one_mul] at a
  have z : Tendsto (fun i => Passage.beam (p i) -
      arc (N i / ((p i).x.b:ℝ)) * G i) F (𝓝 0) := by
    apply squeeze_zero_norm' _ small
    filter_upwards [shot,h] with i u v
    have r := slab (p i) (j i) u.1 u.2.1 u.2.2
    have e := (abs_nonneg _).trans (v 0 (Nat.zero_le _))
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · have l := r (-1) (G i) (E i) e (by
        intro m hm
        rw [neg_one_mul]
        exact (neg_le_abs _).trans (v m hm))
      rw [neg_one_mul] at l
      exact neg_le.mp l
    · simpa only [one_mul] using r 1 (G i) (E i) e (by
        intro m hm
        rw [one_mul]
        exact (le_abs_self _).trans (v m hm))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using z.add a

include shot far small align sm pos mass in
theorem four (ω : ι → ℝ)
    (h : ∀ᶠ i in F, ∀ m ≤ N i, |(∑ k ∈ Finset.range m, response (p i) (j i) k) -
        m * Passage.timed (p i) (mesh i)| ≤ E i) :
    Tendsto (fun i => optical (p i) (ω i) / material (p i)) F (𝓝 4) := by
  apply Passage.coefficient p mesh align sm ω 4 pos
    (by simpa only [← Passage.impulseLaw] using mass)
  have u := (accumulated shot far small mass h).sub mass
  simpa only [← Passage.impulseLaw,div_self (by norm_num : (4:ℝ) ≠ 0),one_mul,sub_self] using u

include shot far small align sm pos mass in
theorem exclude [F.NeBot] (ω : ι → ℝ) (s : ℝ) {G : ι → ℝ} {g : ℝ}
    (lim : Tendsto G F (𝓝 g)) (gap : 0 < s * (A-g))
    (h : ∀ᶠ i in F, ∀ m ≤ N i, s * ((∑ k ∈ Finset.range m, response (p i) (j i) k) -
        m * G i) ≤ E i) :
    ¬ Tendsto (fun i => optical (p i) (ω i) / material (p i)) F (𝓝 4) := by
  intro t
  have u := Passage.calibration p mesh align sm (by
    simpa only [← Passage.impulseLaw] using mass : Tendsto _ F (𝓝 A))
  have v := (t.mul u).const_mul (Real.sqrt 2)
  rw [show Real.sqrt 2 * (4 * (1 / Real.sqrt 2 * (A/4))) = A by field_simp] at v
  have z : Tendsto (fun i => Passage.beam (p i)) F (𝓝 A) := by
    apply v.congr'
    filter_upwards [align,u.eventually_ne (by positivity)] with i a hi
    have ne : material (p i) ≠ 0 := right_ne_zero_of_mul hi
    rw [show optical (p i) (ω i) / material (p i) *
        (Release.conversion (mesh i) * material (p i)) =
        Release.conversion (mesh i) * optical (p i) (ω i) by field_simp,
      Passage.opticalLaw _ a]
    field_simp
  have l := (z.sub ((farArc.comp far).mul lim)).const_mul s
  rw [one_mul] at l
  apply gap.not_ge
  apply le_of_tendsto_of_tendsto l small
  filter_upwards [shot,h] with i a b
  exact slab _ _ a.1 a.2.1 a.2.2 _ _ _ (by simpa using b 0 (Nat.zero_le _)) b


/- A full-wave lower bound forced by four. No stability of the response,
no escape estimate, no summability, no prescribed relation between the
impact and the matter radius, and no bound on the support size are used. -/
include align sm pos mass in
theorem necessary (ω : ι → ℝ)
    (run : ∀ᶠ i in F, (p i).x.j = setup (j i) ∧ (p i).x.b = lateral (j i))
    (t : Tendsto (fun i => optical (p i) (ω i) / material (p i)) F (𝓝 4))
    (c : ℝ) (hc : 0 < c) (lt : c < 1) :
    ∀ᶠ i in F, ∃ m : ℕ, 0 < m ∧
      c * Passage.timed (p i) (mesh i) / 2 * ((p i).x.b + (m:ℝ)) <
        ∑ k ∈ Finset.range m, response (p i) (j i) k := by
  have cal := Passage.calibration p mesh align sm (by
    simpa only [← Passage.impulseLaw] using mass : Tendsto _ F (𝓝 A))
  have z := t.eventually (lt_mem_nhds (show 4*c < 4 by linarith))
  filter_upwards [run,align,sm,z,mass.eventually (lt_mem_nhds pos),
    cal.eventually_ne (by positivity)] with i r a v hi ap hn
  let q := p i
  let J := j i
  let g := c * Passage.timed q (mesh i) / 2
  have gp : 0 < g := by exact div_pos (mul_pos hc ap) (by norm_num)
  have bp : 0 < (q.x.b:ℝ) := by exact_mod_cast q.positiveImpact
  have big : 2 * g < Passage.beam q := by
    have eq : optical q (ω i) / material q = 4 * Passage.beam q / Passage.timed q (mesh i) := by
      have nz := left_ne_zero_of_mul hn
      rw [← mul_div_mul_left _ _ nz,Passage.opticalLaw _ a,Passage.matterLaw _ a v]
      dsimp only [q]
      field_simp
    change 4*c < optical q (ω i) / material q at hi
    rw [eq,lt_div_iff₀ ap] at hi
    unfold g
    linarith
  let n := (left q J).sup (fun l => (depth l).natAbs) + 1
  have cv : covers q J n := fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f:=fun l => (depth l).natAbs) hl)
  by_contra! low
  have b := slab q J r.1 r.2 cv 1 g (g*q.x.b) (by positivity) (by
    intro m _
    rw [one_mul]
    by_cases z : m = 0
    · simp only [z,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul,sub_zero]
      positivity
    have hh : (∑ k ∈ Finset.range m, response q J k) ≤ g * ((q.x.b:ℝ) + m) :=
      low m (Nat.pos_of_ne_zero z)
    linarith only [hh])
  rw [one_mul,mul_div_cancel_right₀ _ bp.ne'] at b
  have top (x : ℝ) : arc x ≤ 1 := by
    rw [arc,div_le_iff₀ (dist_pos (by norm_num) _)]
    nlinarith [dist_sq 1 x,dist_pos (by norm_num : (0:ℝ) < 1) x]
  linarith only [big,b,mul_le_mul_of_nonneg_right (top (n/(q.x.b:ℝ))) gp.le]

end Limits

/- Endpoint form on the same unpushed preparation. -/
theorem fixedProbe (p : Sample) {l : CubicSite} (hl : 0 < lateral l)
    (a : ℝ) (m N : ℕ) (hn : 0 < N) (h : p.p = Passage.record hl a 0 m N hn)
    (n : ℕ) (j : CubicSite) (run : p.x.j = setup j) (side : p.x.b = lateral j)
    {D : ℕ} (all : covers p j D) :
    Passage.beam p - Passage.impulse p n / (p.p.count:ℝ) =
      (∑ k ∈ Finset.range D, step p.x.b k * response p j k) -
      ((lateral l:ℝ)+1)^2 *
        ((PairReflection.stationary l a (m+N) - PairReflection.stationary l a m) / (N:ℝ)) *
        (Receiver.legTime 76 n / Ranging.rate)^2 := by
  rw [exactBeam p j run side all,← Passage.impulseLaw,
    PulseBalance.endpointTarget p hl a m N hn h n]

end LightDeflection.SignedCoefficient
