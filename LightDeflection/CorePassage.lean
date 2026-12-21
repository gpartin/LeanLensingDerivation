import LightDeflection.PairReflection

noncomputable section
namespace LightDeflection.CorePassage
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.Passage LightDeflection.Joint
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1400000

/-- A detector counts travel only between its two thresholds. -/
def ramp (x : Shape) (start L : ℝ) : Shape :=
  fun i => min L (max 0 (x i - start))

theorem clipped (x : Shape) (b : ℝ) {L : ℝ} (h : 0 ≤ L) (i : CubicSite) :
    0 ≤ ramp x b L i ∧ ramp x b L i ≤ L ∧
    (x i ≤ b → ramp x b L i = 0) ∧ (b + L ≤ x i → ramp x b L i = L) := by
  unfold ramp
  refine ⟨le_min h (le_max_left ..),min_le_left ..,?_,?_⟩
  · intro k
    rw [max_eq_left (sub_nonpos.mpr k),min_eq_right h]
  · intro k
    exact min_eq_left (le_trans (by linarith : L ≤ x i - b) (le_max_right ..))

theorem contraction (x : Shape) (b L : ℝ) (i j : CubicSite) :
    |ramp x b L i - ramp x b L j| ≤ |x i - x j| := by
  unfold ramp
  simp only [min_def, max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x i-x j), neg_le_abs (x i-x j)]

/-- Remove any real multiple of the origin value on each directed bond.
Only its quadrature can contribute to phase transport. -/
abbrev Ratio := CubicSite → C19Neighbor → Fin 3 → ℝ
abbrev Size := CubicSite → C19Neighbor → Fin 3 → ℂ

def base (y : Q) : Size := fun i _ k => W y i k
def rest (y : Q) (r : Ratio) : Size :=
  fun i d k => W y (nb i d) k - ↑(r i d k) * W y i k

def cost (D : Patch) (u : Shape) (f : Size) :=
  ∑ i ∈ D, ∑ d : C19Neighbor, |(u (nb i d) - u i)*c19Weight d| *
    ∑ k : Fin 3, Complex.normSq (f i d k)

theorem positive (D : Patch) (u : Shape) (f : Size) : 0 ≤ cost D u f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem project (y : Q) (r : Ratio) (i : CubicSite) (d : C19Neighbor) :
    flow y i (nb i d) = -(1/361) * ∑ k, (star (base y i d k)*rest y r i d k).im := by
  rw [flowArea]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp [base,rest,Complex.mul_im,Complex.mul_re]
  ring

theorem layer (D : Patch) (u : Shape) (y : Q) (r : Ratio) {z : ℝ} (h : 0 ≤ z) :
    722*z*|Matter.drift D u y| ≤ z^2*cost D u (base y) + cost D u (rest y r) := by
  unfold Matter.drift cost
  have l : 0 ≤ 722*z := by positivity
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) l)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) l)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  rw [project y r,abs_mul,abs_mul (-(1/361:ℝ)),abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/361)]
  let b := |(u (nb i d) - u i)*c19Weight d|
  rw [mul_left_comm (722*z) b,mul_left_comm (z^2) b,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← mul_assoc,show 722*z*(1/361) = 2*z by ring]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => PairReflection.productCost _ _ h

variable {q bath : History} {A D : Patch}

def sumCost (D : Patch) (u : Shape) (m N : ℕ) (f : ℕ → Size) :=
  ∑ l ∈ Finset.range N, cost D u (f (m+l+1))

def sent (D : Patch) (u : Shape) (q bath : History) (m N : ℕ) :=
  moment D u q bath (m+N) - moment D u q bath m

theorem transfer (h : Dressed q bath A) (u : Shape) (m N : ℕ)
    (cover : reach A (m+N) ⊆ D) (r : ℕ → Ratio) :
    (361*19*sent D u q bath m N)^2 ≤
      sumCost D u m N (fun n => base (q n)) *
      sumCost D u m N (fun n => rest (q n) (r n)) := by
  have e : (∑ l ∈ Finset.range N, Matter.drift D u (q (m+l+1))) =
      19 * sent D u q bath m N := by
    let f (l) := moment D u q bath (m+l)
    have t : (∑ l ∈ Finset.range N, Matter.drift D u (q (m+l+1))) =
        ∑ l ∈ Finset.range N, 19*(f (l+1)-f l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have z := momentStep h ((reachMono A (Nat.add_le_add_left
        (Nat.le_of_lt (Finset.mem_range.mp hl)) m)).trans cover) u
      unfold f
      rw [← Nat.add_assoc,z]
      ring
    rw [t,← Finset.mul_sum,Finset.sum_range_sub f]
    simp [f,sent]
  rw [mul_assoc,← e]
  apply PairReflection.squarePrice (Finset.sum_nonneg fun _ _ => positive ..)
    (Finset.sum_nonneg fun _ _ => positive ..)
  intro z hz
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ => layer _ _ _ _ hz

/-- The first endpoint counts all charge beyond the starting threshold.
The second counts all charge still short of the target. Both use absolute
values, so opposite charges cannot conceal the error. -/
def missed (D : Patch) (x : Shape) (b L : ℝ) (q bath : History) (m N : ℕ) :=
  (∑ i ∈ D, if x i ≤ b then 0 else |excess q bath m i|) +
  (∑ i ∈ D, if b+L ≤ x i then 0 else |excess q bath (m+N) i|)

theorem endpoint (h : Dressed q bath A) (m N : ℕ) (cover : reach A (m+N) ⊆ D)
    (x : Shape) (b : ℝ) {L : ℝ} (hl : 0 ≤ L) :
    L * (amount A q bath - missed D x b L q bath m N) ≤
      sent D (ramp x b L) q bath m N := by
  have e : amount A q bath = ∑ i ∈ D, excess q bath (m+N) i := by
    simpa [amount,Matter.moment] using (bodyConserved h cover).symm
  unfold sent Matter.moment missed
  rw [e,← Finset.sum_add_distrib,← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨lo,hi,left,right⟩ := clipped x b hl i
  have p : ramp x b L i * excess q bath m i ≤
      L * (if x i ≤ b then 0 else |excess q bath m i|) := by
    split
    next h => simp [left h]
    next => exact (mul_le_mul_of_nonneg_left (le_abs_self _) lo).trans (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
  have t : (L-ramp x b L i) * excess q bath (m+N) i ≤
      L * (if b+L ≤ x i then 0 else |excess q bath (m+N) i|) := by
    split
    next h => simp [right h]
    next => exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hi)).trans (mul_le_mul_of_nonneg_right (sub_le_self _ lo) (abs_nonneg _))
  linarith only [p,t]

/-- The two-site launch, with any signed push, after any transient. -/
def region (j : CubicSite) (m N : ℕ) := reach (Release.pairSet j) (m+N)

def carried (j : CubicSite) (a v : ℝ) (m N : ℕ) (x : Shape) (b L : ℝ) :=
  PairReflection.chargeSum j 0 -
    missed (region j m N) x b L (runBody j a v 0) (history 0) m N

def strength (j : CubicSite) (a v : ℝ) (m N : ℕ) (x : Shape) (b L : ℝ) :=
  sumCost (region j m N) (ramp x b L) m N (fun n => base (runBody j a v 0 n))

def mismatch (j : CubicSite) (a v : ℝ) (m N : ℕ) (x : Shape) (b L : ℝ) (r : ℕ → Ratio) :=
  sumCost (region j m N) (ramp x b L) m N (fun n => rest (runBody j a v 0 n) (r n))

theorem passage (j : CubicSite) (a v : ℝ) (m N : ℕ) (x : Shape) (b : ℝ)
    {L : ℝ} (hl : 0 ≤ L) (r : ℕ → Ratio) (ok : 0 ≤ carried j a v m N x b L) :
    (6859 * L * carried j a v m N x b L)^2 ≤
      strength j a v m N x b L * mismatch j a v m N x b L r := by
  have h : Dressed (runBody j a v 0) (history 0) (Release.pairSet j) :=
    pairDressed _ _ _ environment.self_of_nhds.1
  have q : amount (Release.pairSet j) (runBody j a v 0) (history 0) =
      PairReflection.chargeSum j 0 := (chargePair (radialLink j).1 (driveAt j v) a).self_of_nhds
  have k := endpoint h m N (Finset.Subset.refl _) x b hl
  rw [q] at k
  refine le_trans ?_ (transfer h (ramp x b L) m N (Finset.Subset.refl _) r)
  apply pow_le_pow_left₀ (by positivity)
  unfold carried region
  linarith only [k]

/-- If all crossing components lie on common real lines, the conserved
excess cannot end up beyond the ramp with small errors at both endpoints.
This also covers phase differences of π and arbitrary amplitude changes. -/
theorem locked (h : Dressed q bath A) (m N : ℕ) (cover : reach A (m+N) ⊆ D)
    (x : Shape) (b : ℝ) {L : ℝ} (hl : 0 < L)
    (phase : ∀ l < N, ∀ i ∈ D, ∀ d : C19Neighbor,
      ramp x b L (nb i d) ≠ ramp x b L i → ∀ k,
      (star (W (q (m+l+1)) i k) * W (q (m+l+1)) (nb i d) k).im = 0) :
    amount A q bath ≤ missed D x b L q bath m N := by
  let u := ramp x b L
  let f (l) := moment D u q bath (m+l)
  have eq : f N - f 0 = 0 := by
    rw [← Finset.sum_range_sub f]
    apply Finset.sum_eq_zero
    intro l hl'
    have hl'' := Finset.mem_range.mp hl'
    unfold f
    rw [← Nat.add_assoc,momentStep h ((reachMono A (Nat.add_le_add_left
      (Nat.le_of_lt hl'') m)).trans cover),Matter.drift]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro d _
    by_cases c : u (nb i d) = u i
    · rw [c,sub_self,zero_mul,zero_mul]
    · rw [flowArea,Finset.sum_eq_zero (fun k _ => phase l hl'' i hi d c k),mul_zero,mul_zero]
  have z : sent D u q bath m N = 0 := by simpa [sent,f] using eq
  have e := endpoint h m N cover x b hl.le
  change L * _ ≤ sent D u q bath m N at e
  rw [z] at e
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right e hl)

/-- If at least q0 survives the crossing, the directed area cannot stay
arbitrarily close to a real rescaling at fixed nonzero drift. -/
theorem floor (j : CubicSite) (a v : ℝ) (m N : ℕ) (x : Shape) (b : ℝ)
    {L q0 speed B : ℝ} (r : ℕ → Ratio) (hn : 0 < N)
    (hv : 0 < speed) (hq : 0 < q0) (hp : 0 < B)
    (travel : speed * N ≤ L) (kept : q0 ≤ carried j a v m N x b L)
    (budget : strength j a v m N x b L ≤ B * N) :
    (6859 * speed * q0)^2 / B ≤ mismatch j a v m N x b L r / N := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have hl : 0 ≤ L := (show 0 ≤ speed * (N:ℝ) by positivity).trans travel
  have hy : 0 ≤ mismatch j a v m N x b L r := by
    unfold mismatch sumCost
    exact Finset.sum_nonneg fun _ _ => positive _ _ _
  have bound := passage j a v m N x b hl r (hq.le.trans kept)
  have le : (6859 * speed * q0 * N)^2 ≤ B * N * mismatch j a v m N x b L r := by
    apply le_trans _ (bound.trans (mul_le_mul_of_nonneg_right budget hy))
    apply pow_le_pow_left₀ (by positivity)
    rw [show 6859 * speed * q0 * (N:ℝ) = 6859 * (speed * N) * q0 by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left travel (by norm_num)) kept hq.le (by positivity)
  rw [div_le_div_iff₀ hp n]
  apply le_of_mul_le_mul_right _ n
  linarith only [le]

/-- A uniform positive speed, transported charge and bounded mean strength
are inconsistent with vanishing mean mismatch. The data may vary at each
refinement. No interchange of the time and source limits is required. -/
theorem noSmoothPassage (j : ℕ → CubicSite) (a v : ℕ → ℝ) (m N : ℕ → ℕ)
    (x : ℕ → Shape) (b L : ℕ → ℝ) (r : ℕ → ℕ → Ratio)
    {q0 speed B : ℝ} (hv : 0 < speed) (hq : 0 < q0) (hp : 0 < B)
    (smooth : Tendsto (fun i =>
      mismatch (j i) (a i) (v i) (m i) (N i) (x i) (b i) (L i) (r i) / N i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, 0 < N i → speed * N i ≤ L i →
      strength (j i) (a i) (v i) (m i) (N i) (x i) (b i) (L i) ≤ B * N i →
      carried (j i) (a i) (v i) (m i) (N i) (x i) (b i) (L i) < q0 := by
  have e : 0 < (6859 * speed * q0)^2 / B := by positivity
  filter_upwards [smooth.eventually (gt_mem_nhds e)] with i hi
  intro hn travel budget
  by_contra! h
  exact (not_lt_of_ge (floor _ _ _ _ _ _ _ (r i) hn hv hq hp travel h budget)) hi

end LightDeflection.CorePassage
