import Checks.ClockFrequency
import LightDeflection.TipChain
import LightDeflection.ReceiverTest

noncomputable section
namespace LightDeflection.PulseEntry
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LeanMetric (alpha beta pop0 radius0 reference_data reference_rotors)
open LightDeflection.MaxwellReuse (vac vacPhase)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1250000

/- Finite tandem launch, not a plane wave extended across the whole cut. -/
abbrev path (j : CubicSite) (s : ℝ) := lit (setup j) s

theorem entry (j : CubicSite) {s : ℝ} (hb : Bath (Stage2.history s)) :
    let q := path j s
    let i := nose j 1
    let l := nose j 2
    let c := (q 2).chi i 0
    let P := (Stage2.history s 2).psi i 2
    let Q := (Stage2.history s 2).psi l 2
    let R := (Stage2.history s 2).chi l 2
    c = gain * (q 1).chi j 0 ∧ c ≠ 0 ∧ (q 2).psi i 0 = 0 ∧
    W (q 2) i 1 = c * P ∧
    (q 3).chi l 0 = gain*c*(1+star Q*P/361) ∧
    (q 3).psi l 0 = -gain*c*star R*P/361 ∧ (q 3).psi l 0 ≠ 0 := by
  intro q i l c P Q R
  have a : Arrival q (Stage2.history s) 0 i :=
    atTip exampleLaunch (Real.pi/3) (tandem j) (depth j) hb 0 i
      (by unfold i; rw [atDepth];norm_num)
  have b : Arrival q (Stage2.history s) 1 l :=
    atTip exampleLaunch (Real.pi/3) (tandem j) (depth j) hb 1 l
      (by unfold l; rw [atDepth];norm_num)
  have flat : W (q 1) = 0 := (initial exampleLaunch (Real.pi/3) (tandemTip j) s).flat
  have back1 : back i = j := Matter.tipBack j 0
  have back2 : back l = i := Matter.tipBack j 1
  have first : c = gain * (q 1).chi j 0 := by simpa [flat,back1] using a.chi
  have z : (q 2).psi i 0 = 0 := by simpa [flat] using a.psi
  have u : c ≠ 0 := first.symm ▸ mul_ne_zero gainNe
    (ClockFrequency.launch j j s (by simp [tandem])).2.2.1
  have area : W (q 2) i 1 = c*P := by
    change c * (q 2).psi i 2 - _ * (q 2).psi i 0 = _
    rw [z,a.matter,mul_zero,sub_zero]
  have v : (q 3).psi l 0 = -gain*c*star R*P/361 := by
    rw [show (q 3).psi l 0 = _ from b.psi,back2,area]
    unfold R;ring
  refine ⟨first,u,z,area,?_,v,?_⟩
  · rw [show (q 3).chi l 0 = _ from b.chi,back2,area]
    unfold c Q;ring
  · have nr : R ≠ 0 := norm_pos_iff.mp (by unfold R; linarith [(hb.radius 2 l).1])
    have np : P ≠ 0 := hb.present 2 i
    rw [v]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr gainNe) u)
      (star_ne_zero.mpr nr)) np) (by norm_num)

def ratio := radius0 * pop0 / (361 + pop0^2)

theorem ratioBounds : 0.27 < ratio ∧ ratio < 0.29 := by
  have l : 7.8 < pop0 := by nlinarith only [Modes.base.1,Stability.bathRange.1,reference_data.2.2.1]
  have r : pop0 < 8 := reference_data.2.2.2.1
  have p : 0 < 361+pop0^2 := by positivity
  rw [ratio,lt_div_iff₀ p,div_lt_iff₀ p]
  unfold radius0
  constructor <;> nlinarith only [l,r]

/-- In the matched control the newly induced Ψ signal is opposite to χ
    after restoring the two reference phases. These are transverse fields. -/
theorem conversion (j : CubicSite) :
    let q := path j 0
    let x := (q 3).chi (nose j 2) 0
    let y := (q 3).psi (nose j 2) 0
    x ≠ 0 ∧ y ≠ 0 ∧ BeamChannels.align 3 * y = -(ratio:ℂ)*x := by
  intro q x y
  obtain ⟨_,_,_,_,u,v,nz⟩ := entry j environment.self_of_nhds.1
  change x = _ at u
  change y = _ at v
  rw [(ambient _ _).2,(ambient _ _).2] at u
  rw [(ambient _ _).1,(ambient _ _).2] at v
  have a : star alpha * alpha = 1 := reference_rotors.1
  have b : star beta * beta = 1 := reference_rotors.2.1
  have c : star (beta^2 * (pop0:ℂ)) * (beta^2 * (pop0:ℂ)) = (pop0:ℂ)^2 := by
    rw [star_mul,star_pow,show star (pop0:ℂ) = (pop0:ℂ) by simp]
    linear_combination (star beta * beta + 1)*(pop0:ℂ)^2*b
  have d : BeamChannels.align 3 * (star (alpha^2 * (radius0:ℂ)) * (beta^2 * (pop0:ℂ))) =
      (radius0:ℂ)*pop0 := by
    rw [star_mul,star_pow,show star (radius0:ℂ) = (radius0:ℂ) by simp]
    unfold BeamChannels.align
    rw [show alpha^3 * star alpha * (beta * star beta^3) *
          ((radius0:ℂ) * star alpha^2 * (beta^2 * (pop0:ℂ))) =
          (star alpha * alpha)^3 * (star beta * beta)^3 * radius0 * pop0 by ring,a,b]
    ring
  have e : BeamChannels.align 3 * y = -(ratio:ℂ)*x := by
    rw [v,u,c]
    have p : (361:ℂ)+(pop0:ℂ)^2 ≠ 0 := by
      exact_mod_cast (show (361:ℝ)+pop0^2 ≠ 0 by positivity)
    simp only [ratio,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_ofNat]
    field_simp
    linear_combination -gain * d
  refine ⟨?_,nz,e⟩
  intro zero
  rw [zero,mul_zero] at e
  have t := (mul_eq_zero.mp e).resolve_right nz
  rw [t,zero_mul] at d
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr reference_data.1.ne')
    (Complex.ofReal_ne_zero.mpr reference_data.2.2.1.ne')) d.symm

#print axioms entry
#print axioms conversion

/-- Integral against the inverse of the incident time multiplier. The
    window samples layers 1 through N. It measures coherence per native
    update, not a conversion to the clock of a downstream observer. -/
def record (j : CubicSite) (s : ℝ) (N : ℕ) (i : CubicSite) : ℂ :=
  ∑ n ∈ Finset.range N, vac^n * launchField j s (n+1) i

def edge (j : CubicSite) (s : ℝ) (n : ℕ) (i : CubicSite) : ℂ :=
  vac^n * (star vac * launchField j s (n+1) i - launchField j s n i)

/-- Relative to the populated restoring coefficient. Includes both
    the area response and the change of the local restoring force. -/
def interaction (q : Q) (i : CubicSite) :=
  ((2/361:ℝ):ℂ) * adj (q.psi i) (lap (W q) i) 0 +
    ((Stage2.K:ℂ) - BondCancellation.well q i) * q.chi i 0

def neighbor (x : CubicSite → ℂ) (i : CubicSite) :=
  2 * ∑ d : C19Neighbor, (c19Weight d : ℂ) * x (nb i d)

def load := Stage2.K + 26

theorem loadBounds : 81 < load ∧ load < 82 := by
  unfold load
  rw [← Modes.base.2.1]
  constructor <;> linarith only [reference_data.2.2.2.2.1,reference_data.2.2.2.2.2.1]

theorem matching :
    vac * star vac = 1 ∧ vac + star vac = 2 - 22/361 := by
  refine ⟨by rw [mul_comm]; exact LeanMetric.unit_circle _,?_⟩
  apply Complex.ext <;> norm_num [Complex.star_def,vacPhase.1]

theorem forceStep (j i : CubicSite) (s : ℝ) (n : ℕ) :
    361 * Modes.increment j s n i =
      neighbor (launchField j s (n+1)) i + interaction (path j s (n+1)) i -
      ((load:ℂ) + 22) * launchField j s (n+1) i := by
  dsimp only [Modes.increment]
  rw [BondCancellation.splitKick]
  have e : BondCancellation.selfWeight = 48 := by rw [BondCancellation.selfWeight,Carrier.total];norm_num
  rw [e]
  simp only [show Wave.tick = 1/19 by rfl,BondCancellation.spatial,neighbor,
    interaction,path,load,launchField,Carrier.amp,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_ofNat,Complex.ofReal_one]
  ring

theorem matchedStep (j i : CubicSite) (s : ℝ) (n : ℕ) :
    (load:ℂ) * (vac^n * launchField j s (n+1) i) =
      vac^n * neighbor (launchField j s (n+1)) i +
      vac^n * interaction (path j s (n+1)) i - 361 * (edge j s (n+1) i - edge j s n i) := by
  rw [edge,edge,pow_succ,nativeStep]
  linear_combination
    (vac^n) * forceStep j i s n +
    361 * vac^n * (2 * launchField j s (n+1) i - launchField j s n i +
      Modes.increment j s n i) * matching.1 -
    361 * vac^n * launchField j s (n+1) i * matching.2

def supplied (j : CubicSite) (s : ℝ) (N : ℕ) (i : CubicSite) :=
  ∑ n ∈ Finset.range N, vac^n * interaction (path j s (n+1)) i

def source (j : CubicSite) (s : ℝ) (N : ℕ) (i : CubicSite) :=
  supplied j s N i - 361 * (edge j s N i - edge j s 0 i)

theorem balance (j i : CubicSite) (s : ℝ) (N : ℕ) :
    (load:ℂ) * record j s N i = neighbor (record j s N) i + source j s N i := by
  have eq : (∑ n ∈ Finset.range N, vac^n * neighbor (launchField j s (n+1)) i) =
      neighbor (record j s N) i := by
    unfold neighbor record
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    exact Finset.sum_congr rfl fun n _ => by ring
  conv_lhs => rw [record,Finset.mul_sum]
  simp_rw [matchedStep]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,eq,← Finset.mul_sum,
    Finset.sum_range_sub (fun n => edge j s n i),source,supplied]
  ring

#print axioms balance

/-- A forward station is dark in both prepared layers. Only the last
    boundary term survives in its matched equation. -/
theorem dark (j i : CubicSite) (s : ℝ) (hi : depth j < depth i) :
    edge j s 0 i = 0 := by
  have z (n : ℕ) := (gravityAxial s n i).1
  simp [edge,launchField,Carrier.amp,lit,setup,pair,packet,cross,evolve,Dynamic.join,hi.not_ge,z]

theorem neighborBound (x : CubicSite → ℂ) (i : CubicSite) (M : ℝ)
    (h : ∀ d, ‖x (nb i d)‖ ≤ M) : ‖neighbor x i‖ ≤ 48*M := by
  rw [neighbor,norm_mul,Complex.norm_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)) ?_
  have a : (∑ d : C19Neighbor, ‖(c19Weight d:ℂ) * x (nb i d)‖) ≤
      ∑ d : C19Neighbor, c19Weight d * M := by
    apply Finset.sum_le_sum
    intro d _
    have p : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_left (h d) p
  rw [← Finset.sum_mul,Carrier.total] at a
  linarith

/-- For a fixed record, separate how the measured boundary enters the
    interior from how the field and the finite observation window drive it.
    The recursion is a spatial identity, not a time evolution. -/
def rebuild (r : ℤ) (boundary forcing : CubicSite → ℂ) : ℕ → CubicSite → ℂ
  | 0 => boundary
  | k+1 => fun i => if r < depth i then
      (neighbor (rebuild r boundary forcing k) i + forcing i) / (load:ℂ)
    else boundary i

theorem positive : 0 < load := by linarith [loadBounds.1]

theorem recover (j : CubicSite) (s : ℝ) (N k : ℕ) :
    rebuild (depth j) (record j s N) (source j s N) k = record j s N := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    simp only [rebuild,ih]
    split
    · rw [← balance,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr positive.ne')]
    · rfl

def regenerated (j : CubicSite) (s : ℝ) (N : ℕ) :=
  rebuild (depth j) (fun _ => 0) (source j s N)

/-- Deep enough inside, changing the boundary while holding the exact
    interior source fixed has exponentially small effect. A lattice step
    changes the depth index by at most two. -/
theorem penetration (j : CubicSite) (s : ℝ) (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (cap : ∀ i, depth j < depth i → ‖record j s N i‖ ≤ B) (k : ℕ) (i : CubicSite)
    (hi : depth j + 2*(k:ℤ) < depth i) :
    ‖record j s N i - regenerated j s N k i‖ ≤ (3/5:ℝ)^k * B := by
  induction k generalizing i with
  | zero => simpa [regenerated,rebuild] using cap i (by omega)
  | succ k ih =>
    let x := record j s N
    let y := regenerated j s N k
    have eq : neighbor x i - neighbor y i = neighbor (fun l => x l - y l) i := by
      simp only [neighbor,mul_sub,Finset.sum_sub_distrib]
    have a : ‖neighbor (fun l => x l - y l) i‖ ≤ 48*((3/5:ℝ)^k*B) := by
      apply neighborBound
      intro d
      apply ih
      rw [stepDepth]
      have := (Dynamic.bounds d).1
      omega
    have step : record j s N i - regenerated j s N (k+1) i =
        neighbor (fun l => x l - y l) i / (load:ℂ) := by
      simp only [regenerated,rebuild,ite_eq_left (by omega : depth j < depth i)]
      rw [← eq]
      apply (eq_div_iff (Complex.ofReal_ne_zero.mpr positive.ne')).mpr
      rw [sub_mul,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr positive.ne'),
        mul_comm, balance]
      change neighbor x i + _ - (neighbor y i + _) = _
      ring
    rw [step,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive,div_le_iff₀ positive,
      pow_succ]
    have p : 0 ≤ (3/5:ℝ)^k * B := by positivity
    linarith only [a,mul_le_mul_of_nonneg_left loadBounds.1.le p,p]

#print axioms penetration

/-- Actual finite-support bound, independent of any late-time assumption. -/
def budget (j : CubicSite) (s : ℝ) (N : ℕ) :=
  ∑ i ∈ reach (tandem j) N, ‖record j s N i‖

theorem cap (j : CubicSite) (s : ℝ) (N : ℕ) (i : CubicSite) :
    ‖record j s N i‖ ≤ budget j s N := by
  by_cases h : i ∈ reach (tandem j) N
  · exact Finset.single_le_sum (f:=fun l => ‖record j s N l‖) (fun l _ => norm_nonneg _) h
  have z : record j s N i = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have q : launchField j s (n+1) i = 0 :=
      (Carrier.silent (setup j) s (N:=N) (i:=i) h n (Finset.mem_range.mp hn).le).2
    rw [q,mul_zero]
  rw [z,norm_zero]
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Accumulation of interior terms alone. No bound on the number of
    returns is imposed. -/
theorem driven (j : CubicSite) (s : ℝ) (N : ℕ) {E : ℝ} (he : 0 ≤ E)
    (h : ∀ l, depth j < depth l → ‖source j s N l‖ ≤ E) (k : ℕ) (i : CubicSite) :
    ‖regenerated j s N k i‖ ≤ E/33 := by
  induction k generalizing i with
  | zero => simpa [regenerated,rebuild] using (show 0 ≤ E/33 by positivity)
  | succ k ih =>
    simp only [regenerated,rebuild]
    split
    · next hi =>
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive,div_le_iff₀ positive]
      apply (norm_add_le _ _).trans
      apply (add_le_add (neighborBound _ _ (E/33) (fun d => ih (nb i d))) (h i hi)).trans
      linarith only [mul_le_mul_of_nonneg_right loadBounds.1.le he]
    · rw [norm_zero]; positivity

theorem transition (j : CubicSite) (s : ℝ) (N k : ℕ) (i : CubicSite)
    (hi : depth j + 2*(k:ℤ) < depth i) {E : ℝ} (he : 0 ≤ E)
    (h : ∀ l, depth j < depth l →
      ‖supplied j s N l - 361 * edge j s N l‖ ≤ E) :
    ‖record j s N i‖ ≤ (3/5:ℝ)^k * budget j s N + E/33 := by
  have a : ∀ l, depth j < depth l → ‖source j s N l‖ ≤ E := by
    intro l hl
    rw [source,dark j l s hl,sub_zero]
    exact h l hl
  have t := penetration j s N (B:=budget j s N) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (fun l _ => cap j s N l) k i hi
  calc
    _ ≤ ‖record j s N i - regenerated j s N k i‖ + ‖regenerated j s N k i‖ :=
      by simpa only [sub_add_cancel] using norm_add_le (record j s N i - regenerated j s N k i) (regenerated j s N k i)
    _ ≤ _ := add_le_add t (driven j s N he a k i)

/-- A surviving component requires a comparably large coherent source
    somewhere downstream, including any residual storage at cutoff. -/
theorem necessary (j : CubicSite) (s : ℝ) (N k : ℕ) (i : CubicSite)
    (hi : depth j + 2*(k:ℤ) < depth i) {δ : ℝ} (hd : 0 ≤ δ)
    (survive : (3/5:ℝ)^k * budget j s N + δ < ‖record j s N i‖) :
    ∃ l, depth j < depth l ∧ 33 * δ < ‖supplied j s N l - 361 * edge j s N l‖ := by
  by_contra! none
  have e := transition j s N k i hi (E:=33*δ) (by positivity) none
  linarith

#print axioms ratioBounds
#print axioms necessary

/-- Successive coherent records retain the whole signal, including frequencies
    different from the original carrier. Successive differences recover the layers. -/
def datum (j : CubicSite) (s : ℝ) (n : ℕ) (i : CubicSite) :=
  (source j s (n+1) i - source j s n i) / vac^n

theorem datumEq (j : CubicSite) (s : ℝ) (n : ℕ) (i : CubicSite) :
    datum j s n i = (load:ℂ)*launchField j s (n+1) i - neighbor (launchField j s (n+1)) i := by
  have e : neighbor (record j s (n+1)) i = neighbor (record j s n) i +
      vac^n * neighbor (launchField j s (n+1)) i := by
    simp only [neighbor,record,Finset.sum_range_succ,mul_add,Finset.sum_add_distrib]
    rw [add_right_inj]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have r : record j s (n+1) i = record j s n i + vac^n * launchField j s (n+1) i :=
    Finset.sum_range_succ _ _
  have u := balance j i s (n+1)
  rw [e,r] at u
  apply (div_eq_iff (pow_ne_zero n (left_ne_zero_of_mul_eq_one matching.1))).mpr
  linear_combination balance j i s n - u

def tangent (j : CubicSite) (n : ℕ) (i : CubicSite) :=
  (PulseInteractions.rates j n).chi i 0

def response (j : CubicSite) (n : ℕ) (i : CubicSite) :=
  deriv (fun s => datum j s n i) 0

theorem responseEq (j : CubicSite) (n : ℕ) (i : CubicSite) :
    response j n i = (load:ℂ)*tangent j (n+1) i - neighbor (tangent j (n+1)) i := by
  have h (l : CubicSite) : HasDerivAt (fun s => launchField j s (n+1) l) (tangent j (n+1) l) 0 :=
    (PulseInteractions.native j (n+1)).1 l 0
  have g := HasDerivAt.fun_sum (u:=Finset.univ) (fun d _ =>
    (h (nb i d)).const_mul (c19Weight d:ℂ))
  unfold response
  simp_rw [datumEq]
  exact (((h i).const_mul (load:ℂ)).fun_sub (g.const_mul 2)).deriv

/-- Successive spatial substitutions at a fixed time. No time marching. -/
def solve (g : CubicSite → ℂ) : ℕ → CubicSite → ℂ
  | 0 => fun _ => 0
  | k+1 => fun i => (neighbor (solve g k) i + g i) / (load:ℂ)

theorem spatialError (x g : CubicSite → ℂ)
    (h : ∀ i, g i = (load:ℂ)*x i - neighbor x i)
    {B : ℝ} (hb : 0 ≤ B) (capX : ∀ i, ‖x i‖ ≤ B) (k : ℕ) (i : CubicSite) :
    ‖solve g k i - x i‖ ≤ (3/5:ℝ)^k * B := by
  induction k generalizing i with
  | zero => simpa [solve] using capX i
  | succ k ih =>
    have e : solve g (k+1) i - x i =
        neighbor (fun l => solve g k l - x l) i / (load:ℂ) := by
      simp only [solve,h,neighbor,mul_sub,Finset.sum_sub_distrib]
      have nz := Complex.ofReal_ne_zero.mpr positive.ne'
      field_simp
      ring
    rw [e,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive,div_le_iff₀ positive,
      pow_succ]
    apply (neighborBound _ _ _ (fun d => ih (nb i d))).trans
    have p : 0 ≤ (3/5:ℝ)^k * B := by positivity
    linarith only [p,mul_le_mul_of_nonneg_left loadBounds.1.le p]

theorem allLayers (j : CubicSite) (n : ℕ) (i : CubicSite) :
    Tendsto (fun k => solve (response j n) k i) atTop (𝓝 (tangent j (n+1) i)) := by
  let B := ∑ l ∈ reach (tandem j) n, ‖tangent j (n+1) l‖
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have bound (l : CubicSite) : ‖tangent j (n+1) l‖ ≤ B := by
    by_cases h : l ∈ reach (tandem j) n
    · exact Finset.single_le_sum (f:=fun a => ‖tangent j (n+1) a‖) (fun _ _ => norm_nonneg _) h
    have t : HasDerivAt (fun s => launchField j s (n+1) l) (tangent j (n+1) l) 0 :=
      (PulseInteractions.native j (n+1)).1 l 0
    have e : (fun s => launchField j s (n+1) l) = fun _ : ℝ => (0:ℂ) :=
      funext fun s => (Carrier.silent (setup j) s (N:=n) (i:=l) h n le_rfl).2
    rw [e] at t
    rw [← t.deriv,deriv_const,norm_zero]
    exact hb
  have z : Tendsto (fun k : ℕ => (3/5:ℝ)^k * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/5)
      (by norm_num)).mul_const B
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) (fun k =>
    spatialError _ _ (responseEq j n) hb bound k i) z

#print axioms allLayers

/-- The beam can return. All prefix differences are taken at their
    actual indices, with the same control and all four final energies. -/
def decoded (j : CubicSite) (k : ℕ) : Modes.Field
  | 0 => fun _ => 0
  | n+1 => PulseInteractions.skew j (solve (response j n) k)

theorem zeroStart (j i : CubicSite) : tangent j 0 i = 0 := by
  have d : HasDerivAt (fun s => OpticalReflection.wave (setup j) s 0 i)
      (tangent j 0 i) 0 := (PulseInteractions.native j 0).1 i 0
  have e : (fun s => OpticalReflection.wave (setup j) s 0 i) =
      fun _ : ℝ => OpticalReflection.wave (setup j) 0 0 i :=
    funext fun s => congrFun (OpticalReflection.fixedStart (setup j) s 0 (.inl rfl)) i
  rw [e] at d
  rw [← d.deriv,deriv_const]

theorem decode (j : CubicSite) :
    Tendsto (decoded j) atTop (𝓝 (fun n i => PulseInteractions.dy j n i)) := by
  apply tendsto_pi_nhds.mpr
  intro n
  apply tendsto_pi_nhds.mpr
  intro i
  cases n with
  | zero =>
    change Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 (PulseInteractions.skew j (tangent j 0) i))
    simp only [PulseInteractions.skew,zeroStart,sub_zero,zero_div]
    exact tendsto_const_nhds
  | succ n =>
    exact ((allLayers j n i).sub (allLayers j n (mirror (lateral j) i))).div_const 2

open PulseFlyby (Flight shot energy turn)
def detector (f : Flight) (N : ℕ) (x : Modes.Field) :=
  PulseFlyby.project f (fun t =>
    OpticalReflection.scan (OpticalReflection.screen (shot f N)) f.b N t
      (OpticalReflection.wave f.run 0) x / energy f N t)

theorem continuousRead (f : Flight) (N : ℕ) : Continuous (detector f N) := by
  have c (t : ℤ) : Continuous (fun x : Modes.Field =>
      OpticalReflection.scan (OpticalReflection.screen (shot f N)) f.b N t
        (OpticalReflection.wave f.run 0) x / energy f N t) := by
    apply Continuous.div_const
    unfold OpticalReflection.scan Flyby.plane
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro d _
    by_cases h : t ≤ depth i ∧ depth (nb i d) < t
    · simp only [h]
      have b : Continuous (fun x : Modes.Field =>
          OpticalReflection.transfer (OpticalReflection.wave f.run 0) x N i d) := by
        unfold OpticalReflection.transfer
        apply continuous_finsetSum
        intro n _
        simp only [OpticalReflection.link,dotR]
        fun_prop
      exact continuous_const.mul b
    · simp only [h,ite_false]
      exact continuous_const
  exact ((c f.c |>.sub (c f.a)).div_const _).sub ((c f.e |>.sub (c f.d)).div_const _)

/-- Full signed angle for each finite cutoff. k here is spatial
    inversion order. It is neither elapsed time nor refinement. -/
theorem fourReceivers (f : Flight) (j : CubicSite) (N : ℕ)
    (launch : f.run = setup j) (hb : f.b = lateral j) :
    Tendsto (fun k => detector f N (decoded j k)) atTop (𝓝 (turn f N)) := by
  rw [PulseFlyby.fieldLaw f j N launch hb]
  exact ((continuousRead f N).tendsto _).comp (decode j)

#print axioms fourReceivers

/-- Compare instantaneous polarization coordinates at two different
    front sites in the uniform control. These are not power fractions. -/
theorem redistribution (j : CubicSite) :
    let q := path j 0
    let share := fun n i => BeamChannels.highPart ((q n).chi i 0)
      (BeamChannels.align n * (q n).psi i 0) / (q n).chi i 0
    let r := BeamChannels.a
    let t := BeamChannels.b
    let p := r/(r-t)
    let w := (r+ratio)/(r-t)
    share 2 (nose j 1) = (p:ℂ) ∧ share 3 (nose j 2) = (w:ℂ) ∧
    0 < p ∧ 3.7*p < w ∧ w < 0.01 := by
  intro q share r t p w
  obtain ⟨_,u,z,_⟩ := entry j environment.self_of_nhds.1
  obtain ⟨v,_,c⟩ := conversion j
  have a : 0 < r := BeamChannels.gap.1
  have b : r < 1/10 := BeamChannels.gap.2.1
  have h : t < -40 := BeamChannels.gap.2.2
  have den : 0 < r-t := by linarith

  refine ⟨?_,?_,div_pos a den,?_,?_⟩
  · unfold share q
    rw [z,mul_zero]
    simp only [BeamChannels.highPart,p,r,t,Complex.ofReal_div,Complex.ofReal_sub,sub_zero]
    field_simp
  · unfold share q
    rw [c]
    simp only [BeamChannels.highPart,w,r,t,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub]
    field_simp
    ring
  · unfold p w
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right den]
    linarith only [b,ratioBounds.1]
  · apply (div_lt_iff₀ den).mpr
    linarith only [b,h,ratioBounds.2]

#print axioms redistribution

end LightDeflection.PulseEntry
