import Checks.InverseLight
noncomputable section
namespace LightDeflection.FourthForce
open Filter Topology
open LightDeflection.PulseFlyby (Flight energy turn measurable)
open LightDeflection.LateSettle (weak hist diagonal storeLayer w weight drift)
open LightDeflection.InverseLight (required fieldMoment room span g)
set_option maxHeartbeats 500000

variable (f : Flight)
def H (n : ℕ) := weak f hist n f.e
def J (n : ℕ) := weak f diagonal n f.e
def S (n : ℕ) := weak f storeLayer n f.e
def D := drift (H f)

theorem start : J f 0 = 0 ∧ H f 0 = 0 := by
  have a : LateSettle.raw f diagonal 0 f.e = fun _ => 0 := by
    funext s
    simp [LateSettle.raw,BondCancellation.readChange,PulseFlyby.shot,Dynamic.Flyby.plane,
      diagonal,BondCancellation.skew,OpticalReflection.fixedStart f.run s 0 (.inl rfl),
      OpticalReflection.fixedStart f.run s 1 (.inr rfl)]
  have b : LateSettle.raw f hist 0 f.e = fun _ => 0 := by
    funext s
    simp [LateSettle.raw,BondCancellation.readChange,PulseFlyby.shot,Dynamic.Flyby.plane,
      hist,BondCancellation.first]
  simp [J,H,weak,a,b]

/-- Exact fourth-plane force balance before dividing by any measured flux. -/
theorem finiteSum (n : ℕ) :
    J f n = (∑ k ∈ Finset.range n, weight k * H f (k+1)) + H f n / w n := by
  induction n with
  | zero => simp [(start f).1,(start f).2]
  | succ n ih =>
    have e : (H f (n+1) - H f n) / w n = J f (n+1) - J f n := by
      rw [H,H,LateSettle.weakStep,add_sub_cancel_left,w,mul_div_cancel_left₀]
      · rfl
      · positivity
    rw [Finset.sum_range_succ,weight]
    linear_combination ih - e

theorem sumForce {B : ℝ} (hb : ∀ n, |H f n| ≤ B) :
    HasSum (fun k => weight k * H f (k+1)) (D f) := by
  have s : Summable (fun k => weight k * H f (k+1)) := by
    apply (LateSettle.massTwo.summable.mul_right B).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (LateSettle.weightPos k)]
    exact mul_le_mul_of_nonneg_left (hb (k+1)) (LateSettle.weightPos k)
  exact s.hasSum

/-- The tail mass is exactly reciprocal in the half-step clock. -/
theorem tailMass (n : ℕ) : (∑' k, weight (k+n)) = 1 / w n := by
  have eq := LateSettle.massTwo.summable.sum_add_tsum_nat_add n
  rw [LateSettle.massTwo.tsum_eq] at eq
  have t : (∑ k ∈ Finset.range n, weight k) = 2 - 1 / w n := by
    unfold weight
    rw [Finset.sum_range_sub' (fun k => 1 / w k)]
    norm_num [w]
  linarith


/-- After subtracting the drift, the fourth moment is storage minus a
positive weighted mean of the remaining signed force history. -/
theorem mean {B : ℝ} (hb : ∀ k, |H f k| ≤ B) (n : ℕ) (a : ℝ) :
    fieldMoment f n f.e - S f n - n * D f + a =
      (a - H f n) / (2*n+1) +
      n * ∑' k, weight (k+n) * (a - H f (k+n+1)) := by
  have t := sumForce f hb
  have split := t.summable.sum_add_tsum_nat_add n
  rw [t.tsum_eq] at split
  have sw := (summable_nat_add_iff n).mpr LateSettle.massTwo.summable
  have sh := (summable_nat_add_iff n).mpr t.summable
  simp only [mul_sub]
  rw [Summable.tsum_sub (sw.mul_right a) sh,sw.tsum_mul_right,tailMass]
  change S f n + (n:ℝ)*J f n - H f n - S f n - (n:ℝ)*D f + a = _
  rw [finiteSum,← split]
  unfold w
  field_simp
  ring

theorem sharp {B : ℝ} (hb : ∀ k, |H f k| ≤ B) {n : ℕ} {a ε : ℝ}
    (band : ∀ m, n ≤ m → |a - H f m| ≤ ε) :
    |fieldMoment f n f.e - S f n - n * D f + a| ≤ ε := by
  have sw := (summable_nat_add_iff n).mpr LateSettle.massTwo.summable
  have sh := (summable_nat_add_iff n).mpr (sumForce f hb).summable
  have st : Summable (fun k => weight (k+n) * (a-H f (k+n+1))) := by
    simp only [mul_sub]
    exact (sw.mul_right a).sub sh
  have bound : |∑' k, weight (k+n) * (a-H f (k+n+1))| ≤ (1 / w n)*ε := by
    rw [← tailMass,← sw.tsum_mul_right]
    have u := norm_tsum_le_tsum_norm st.norm
    simp only [Real.norm_eq_abs] at u
    refine u.trans (st.abs.tsum_le_tsum ?_ (sw.mul_right ε))
    intro k
    rw [abs_mul,abs_of_nonneg (LateSettle.weightPos _)]
    exact mul_le_mul_of_nonneg_left (band _ (by omega)) (LateSettle.weightPos _)
  rw [mean f hb n a]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2*n+1),abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  refine (add_le_add (div_le_div_of_nonneg_right (band n le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg n))).trans_eq ?_
  unfold w
  field_simp
  ring

/-- No convergence rate for H is required. -/
theorem settled {a : ℝ} (h : Tendsto (H f) atTop (𝓝 a)) :
    Tendsto (fun n => fieldMoment f n f.e - S f n - n * D f) atTop (𝓝 (-a)) := by
  obtain ⟨B,b⟩ := h.abs.bddAbove_range
  have hb : ∀ k, |H f k| ≤ B := fun k => b (Set.mem_range_self k)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hn⟩ := Metric.tendsto_atTop.mp h (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with n nn
  rw [Real.dist_eq,sub_neg_eq_add]
  exact lt_of_le_of_lt (sharp f hb (a := a) (fun m hm => by
    simpa only [Real.dist_eq,abs_sub_comm] using (hn m (nn.trans hm)).le)) (half_lt_self he)

theorem rate {B : ℝ} (hb : ∀ k, |H f k| ≤ B) :
    Tendsto (fun n : ℕ => (fieldMoment f n f.e - S f n) / n) atTop (𝓝 (D f)) := by
  have big := tendsto_natCast_atTop_atTop (R := ℝ)
  have small := (tendsto_const_nhds (x := B)).div_atTop big
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [small.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with n hn np
  have z : 0 < (n:ℝ) := by exact_mod_cast np
  have k := sharp f hb (n := n) (a := 0) (ε := B) (fun m _ => by simpa using hb m)
  rw [add_zero] at k
  rw [Real.dist_eq,show (fieldMoment f n f.e - S f n) / n - D f =
    (fieldMoment f n f.e - S f n - n * D f) / n by field_simp,abs_div,abs_of_pos z]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right k z.le) hn

open LightDeflection.RadarMatch (Aligned)
variable (p : Aligned)

/-- The right side uses storage and the first three planes, plus only
the fourth flux. It never uses the fourth signed moment. -/
def target (n : ℕ) := S p.f n - required p.f n (g p)
def margin (n : ℕ) := required p.f n (g p) - fieldMoment p.f n p.f.e

theorem exact (n : ℕ) (ok : measurable p.f n) :
    margin p n = (turn p.f n / g p - 4) * room p.f n (g p) := by
  have h := InverseLight.positive p
  rw [margin,InverseLight.solve _ _ _ ok,room]
  field_simp

theorem linear {B t : ℝ} (hb : ∀ k, |H p.f k| ≤ B)
    (ht : Tendsto (target p) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => margin p n / n) atTop (𝓝 (-D p.f)) := by
  have h := ((ht.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add (rate p.f hb)).neg
  rw [zero_add] at h
  apply h.congr
  intro n
  simp only [target,margin]
  ring

theorem finite_iff {a t : ℝ} (h : Tendsto (H p.f) atTop (𝓝 a))
    (ht : Tendsto (target p) atTop (𝓝 t)) :
    Tendsto (margin p) atTop (𝓝 0) ↔ D p.f = 0 ∧ a = t := by
  have m := (ht.add (settled p.f h)).neg
  have value (z : D p.f = 0) : Tendsto (margin p) atTop (𝓝 (a-t)) := by
    rw [show -(t + -a) = a-t by ring] at m
    apply m.congr
    intro n
    simp only [target,margin,z]
    ring
  constructor
  · intro hm
    obtain ⟨B,b⟩ := h.abs.bddAbove_range
    have l := linear p (B := B) (fun k => b (Set.mem_range_self k)) ht
    have z := tendsto_nhds_unique l (hm.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [neg_eq_zero] at z
    exact ⟨z,sub_eq_zero.mp (tendsto_nhds_unique (value z) hm)⟩
  · rintro ⟨z,rfl⟩
    simpa using value z

def response (n : ℕ) := turn p.f n / g p

/-- Every finite response requires cancellation, even if the fourth
force history oscillates. No rate of convergence of the flux is used. -/
theorem cancellation {B t e c : ℝ} (hb : ∀ k, |H p.f k| ≤ B)
    (ht : Tendsto (target p) atTop (𝓝 t))
    (flux : Tendsto (fun n => energy p.f n p.f.e) atTop (𝓝 e))
    (ok : ∀ᶠ n in atTop, measurable p.f n)
    (hc : Tendsto (response p) atTop (𝓝 c)) : D p.f = 0 := by
  have v := ((hc.sub_const 4).mul ((flux.mul_const (span p.f)).mul_const (g p))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have z : Tendsto (fun n : ℕ => margin p n / n) atTop (𝓝 0) := by
    apply v.congr'
    filter_upwards [ok] with n hn
    rw [exact p n hn]
    rfl
  exact neg_eq_zero.mp (tendsto_nhds_unique (linear p hb ht) z)

/-- Compute the entire late response, with no specified value of c. -/
theorem value {a t e : ℝ} (h : Tendsto (H p.f) atTop (𝓝 a))
    (ht : Tendsto (target p) atTop (𝓝 t))
    (flux : Tendsto (fun n => energy p.f n p.f.e) atTop (𝓝 e))
    (he : 0 < e) (ok : ∀ᶠ n in atTop, measurable p.f n) (z : D p.f = 0) :
    Tendsto (response p) atTop (𝓝 (4 + (a-t) / (e * span p.f * g p))) := by
  have m : Tendsto (margin p) atTop (𝓝 (a-t)) := by
    have b := (ht.add (settled p.f h)).neg
    rw [show -(t + -a) = a-t by ring] at b
    apply b.congr
    intro n
    simp only [target,margin,z]
    ring
  have pos := mul_pos (mul_pos he (InverseLight.spanPos p.f)) (InverseLight.positive p)
  apply ((m.div ((flux.mul_const (span p.f)).mul_const (g p)) pos.ne').const_add 4).congr'
  filter_upwards [ok] with n hn
  change 4 + margin p n / room p.f n (g p) = response p n
  rw [exact p n hn,mul_div_cancel_right₀ _ (InverseLight.roomPos _ _ (InverseLight.positive p) hn).ne']
  unfold response
  ring

theorem strictWeight (k : ℕ) : 0 < weight k := by
  unfold weight w
  apply sub_pos.mpr
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

/-- A nonzero, one-sided cumulative interaction can never give a finite
coefficient under the stated conditions, even if all late forces are small. -/
theorem bothSigns {B t e c : ℝ} (hb : ∀ k, |H p.f k| ≤ B)
    (ht : Tendsto (target p) atTop (𝓝 t))
    (flux : Tendsto (fun n => energy p.f n p.f.e) atTop (𝓝 e))
    (ok : ∀ᶠ n in atTop, measurable p.f n)
    (hc : Tendsto (response p) atTop (𝓝 c))
    (active : ∃ n, H p.f (n+1) ≠ 0) :
    (∃ i, H p.f (i+1) < 0) ∧ ∃ j, 0 < H p.f (j+1) := by
  obtain ⟨n,hn⟩ := active
  have zero := cancellation p hb ht flux ok hc
  have s := sumForce p.f hb
  rw [zero] at s
  constructor
  · by_contra! h
    have u := s.summable.le_tsum n (fun i _ => mul_nonneg (strictWeight i).le (h i))
    rw [s.tsum_eq] at u
    exact (mul_pos (strictWeight n) (lt_of_le_of_ne (h n) (Ne.symm hn))).not_ge u
  · by_contra! h
    have u := s.neg.summable.le_tsum n
      (fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (strictWeight i).le (h i)))
    rw [s.neg.tsum_eq,neg_zero] at u
    exact (neg_pos.mpr (mul_neg_of_pos_of_neg (strictWeight n) (lt_of_le_of_ne (h n) hn))).not_ge u

#print axioms sharp
#print axioms cancellation
#print axioms bothSigns
#print axioms value

/-- Even bounded proximity to four at late cuts forces exact cancellation.
No limit of the measured angle or of H is presumed. -/
theorem boundedTest {B t e : ℝ} (hb : ∀ k, |H p.f k| ≤ B)
    (ht : Tendsto (target p) atTop (𝓝 t))
    (flux : Tendsto (fun n => energy p.f n p.f.e) atTop (𝓝 e))
    (band : ∀ᶠ n in atTop, |margin p n| < 1 * room p.f n (g p)) :
    D p.f = 0 := by
  have b := ((flux.mul_const (span p.f)).mul_const (g p)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have l := le_of_tendsto_of_tendsto (linear p hb ht).abs b (by
    filter_upwards [band,eventually_gt_atTop 0] with n hn hp
    rw [one_mul] at hn
    rw [abs_div,abs_of_pos (by exact_mod_cast hp : 0 < (n:ℝ))]
    exact div_le_div_of_nonneg_right hn.le (Nat.cast_nonneg n))
  exact neg_eq_zero.mp (abs_nonpos_iff.mp l)

/-- The actual inverse test across an outer family, retaining the native lattice.
No fourth moment or deflection limit appears among the hypotheses. -/
theorem family (P : ℕ → Aligned) (a t e : ℕ → ℝ)
    (history : ∀ᶠ i in atTop, Tendsto (H (P i).f) atTop (𝓝 (a i)))
    (rest : ∀ᶠ i in atTop, Tendsto (target (P i)) atTop (𝓝 (t i)))
    (flux : ∀ᶠ i in atTop, Tendsto (fun n => energy (P i).f n (P i).f.e) atTop (𝓝 (e i)))
    (pos : ∀ᶠ i in atTop, 0 < e i)
    (live : ∀ᶠ i in atTop, ∀ᶠ n in atTop, measurable (P i).f n) :
    InverseLight.nativeBalance P ↔
      (∀ᶠ i in atTop, D (P i).f = 0) ∧
      Tendsto (fun i => (a i - t i) / (e i * span (P i).f * g (P i))) atTop (𝓝 0) := by
  let gap := fun i => (a i - t i) / (e i * span (P i).f * g (P i))
  have lim (z : ∀ᶠ i in atTop, D (P i).f = 0) :
      ∀ᶠ i in atTop, Tendsto (fun n => |response (P i) n - 4|) atTop (𝓝 |gap i|) := by
    filter_upwards [history,rest,flux,pos,live,z] with i h r w u l d
    have v := ((value (P i) h r w u l d).sub_const 4).abs
    rw [show 4 + (a i-t i)/(e i * span (P i).f * g (P i)) - 4 = gap i by unfold gap; ring] at v
    exact v
  constructor
  · intro b
    have z : ∀ᶠ i in atTop, D (P i).f = 0 := by
      filter_upwards [history,rest,flux,b 1 one_pos] with i h r w l
      obtain ⟨B,u⟩ := h.abs.bddAbove_range
      exact boundedTest (P i) (B := B) (fun n => u (Set.mem_range_self n)) r w
        (l.mono fun _ hl => hl.2)
    refine ⟨z,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
    filter_upwards [lim z,b (ε/2) (half_pos he)] with i h u
    rw [Real.dist_eq,sub_zero]
    refine lt_of_le_of_lt (le_of_tendsto h ?_) (half_lt_self he)
    filter_upwards [u] with n w
    exact ((InverseLight.exactBand _ _ w.1 _).mp w.2).le
  · rintro ⟨z,v⟩ ε he
    filter_upwards [lim z,live,Metric.tendsto_nhds.mp v ε he] with i h l w
    rw [Real.dist_eq,sub_zero] at w
    filter_upwards [l,h.eventually (gt_mem_nhds w)] with n ok u
    exact ⟨ok,(InverseLight.exactBand _ _ ok _).mpr u⟩

#print axioms family

end LightDeflection.FourthForce
