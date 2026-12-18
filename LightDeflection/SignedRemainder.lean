import LightDeflection.DirectLimit
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


namespace Serial

/-- If T advances by the two adjacent readings, H is the signed
time-weighted sum of the decreases of f (up to T 0). -/
def Law (f T H : ℕ → ℝ) :=
  (∀ n, T (n+1) = T n + f n + f (n+1)) ∧
  ∀ n, H n = T n - 2*(n:ℝ)*f n

variable {f T H : ℕ → ℝ}

theorem negative (h : Law f T H) :
    Law (fun n => -f n) (fun n => -T n) (fun n => -H n) := by
  constructor <;> intro n <;> dsimp only
  · rw [h.1]; ring
  · rw [h.2]; ring

/-- At a record low of f there is a one-sided trapezoid bound. -/
theorem atLow (h : Law f T H) {u v : ℕ} (le : u ≤ v)
    (low : ∀ i ∈ Finset.Icc u v, f v ≤ f i) :
    T u - 2*(u:ℝ)*f v ≤ H v := by
  rw [h.2]
  have step (i : ℕ) (a : u ≤ i) (b : i ≤ v) :
      T u - 2*(u:ℝ)*f v ≤ T i - 2*(i:ℝ)*f v := by
    induction i, a using Nat.le_induction with
    | base => exact le_rfl
    | succ i a ih =>
      rw [h.1,Nat.cast_succ]
      linarith only [ih (by omega),low i (Finset.mem_Icc.mpr ⟨a,by omega⟩),
        low (i+1) (Finset.mem_Icc.mpr ⟨by omega,b⟩)]
  exact step v le le_rfl

theorem upper (h : Law f T H) {u m : ℕ} (le : u ≤ m) {b : ℝ}
    (cap : ∀ i ∈ Finset.Icc u m, H i ≤ b) :
    T u - 2*(u:ℝ)*f m ≤ b := by
  obtain ⟨v,hv,low⟩ := Finset.exists_min_image (Finset.Icc u m) f
    ⟨u,Finset.mem_Icc.mpr ⟨le_rfl,le⟩⟩
  obtain ⟨a,d⟩ := Finset.mem_Icc.mp hv
  have c := atLow h a (fun i hi => low i (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans d⟩))
  have e := mul_le_mul_of_nonneg_left (low m (Finset.mem_Icc.mpr ⟨le,le_rfl⟩))
    (show (0:ℝ) ≤ 2*u by positivity)
  linarith only [c,e,cap v hv]

theorem interval (h : Law f T H) {u m : ℕ} (le : u ≤ m) {a b : ℝ}
    (cap : ∀ i ∈ Finset.Icc u m, a ≤ H i ∧ H i ≤ b) :
    a ≤ T u - 2*(u:ℝ)*f m ∧ T u - 2*(u:ℝ)*f m ≤ b := by
  refine ⟨?_,upper h le (fun i hi => (cap i hi).2)⟩
  have p := upper (negative h) le (b:=-a) (fun i hi => neg_le_neg (cap i hi).1)
  linarith only [p]

theorem settles (h : Law f T H) {B : ℝ} (bound : ∀ i, |H i| ≤ B) :
    ∃ v, Tendsto f atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (B/ε)
  have hB := (abs_nonneg _).trans (bound 0)
  have p : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg hB he.le) hn
  have r := (div_lt_iff₀ he).mp hn
  refine ⟨n,?_⟩
  intro m hm k hk
  have x := interval h hm (fun i _ => abs_le.mp (bound i))
  have y := interval h hk (fun i _ => abs_le.mp (bound i))
  rw [Real.dist_eq,abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ p.le <;>
    linarith only [x.1,x.2,y.1,y.2,r]

theorem late (h : Law f T H) {v : ℝ} (lim : Tendsto f atTop (𝓝 v))
    (u : ℕ) {a b : ℝ} (cap : ∀ i, u ≤ i → a ≤ H i ∧ H i ≤ b) :
    a ≤ T u - 2*(u:ℝ)*v ∧ T u - 2*(u:ℝ)*v ≤ b := by
  have t := (lim.const_mul (2*(u:ℝ))).const_sub (T u)
  have e : ∀ᶠ m in atTop, a ≤ T u - 2*(u:ℝ)*f m ∧ T u - 2*(u:ℝ)*f m ≤ b :=
    (eventually_ge_atTop u).mono fun _ le => interval h le
      (fun i hi => cap i (Finset.mem_Icc.mp hi).1)
  exact ⟨ge_of_tendsto t (e.mono fun _ x => x.1),le_of_tendsto t (e.mono fun _ x => x.2)⟩


theorem rate (h : Law f T H) {v a ε : ℝ} (lim : Tendsto f atTop (𝓝 v)) (n : ℕ)
    (cap : ∀ i, n ≤ i → |H i - a| ≤ ε) :
    |T n - 2*(n:ℝ)*v - a| ≤ ε ∧ (n:ℝ)*|f n-v| ≤ ε := by
  have p := late h lim n (a:=a-ε) (b:=a+ε) (fun i hi => by
    have q := abs_le.mp (cap i hi)
    constructor <;> linarith only [q.1,q.2])
  have q := abs_le.mp (cap n le_rfl)
  constructor
  · rw [abs_le]; constructor <;> linarith only [p.1,p.2]
  · rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul,abs_le]
    constructor <;> linarith only [p.1,p.2,q.1,q.2,h.2 n]

theorem asymptotic (h : Law f T H) {a : ℝ} (conv : Tendsto H atTop (𝓝 a)) :
    ∃ v, Tendsto f atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => (n:ℝ)*|f n-v|) atTop (𝓝 0) ∧
      Tendsto (fun n => T n - 2*(n:ℝ)*v) atTop (𝓝 a) := by
  have bd : ∃ C, ∀ i, |H i| ≤ C := by
    obtain ⟨N,HN⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp conv) 1 (by norm_num))
    let S := ∑ k ∈ Finset.range N, |H k|
    have z : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    refine ⟨S + |a| + 1,fun i => ?_⟩
    by_cases hi : i < N
    · have e : |H i| ≤ S := Finset.single_le_sum (f:=fun k => |H k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi)
      linarith [abs_nonneg a]
    · have q := HN i (by omega)
      rw [Real.dist_eq] at q
      linarith [abs_sub_abs_le_abs_sub (H i) a]
  obtain ⟨C,r⟩ := bd
  obtain ⟨v,lim⟩ := settles h r
  refine ⟨v,lim,?_,?_⟩
  all_goals
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨N,HN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp conv) (ε/2) (by positivity))
    filter_upwards [eventually_ge_atTop N] with n hn
    have q := rate h lim n (a:=a) (ε:=ε/2) (fun i hi => by
      simpa only [Real.dist_eq] using (HN i (hn.trans hi)).le)
    rw [Real.dist_eq]
  · rw [sub_zero,abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt q.2 (by linarith)
  · exact lt_of_le_of_lt q.1 (by linarith)

end Serial
end LightDeflection.Dynamic.Flyby.Modes
