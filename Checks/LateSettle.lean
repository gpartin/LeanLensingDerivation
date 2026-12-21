import Checks.PulseEntry
import Checks.RadarMatch

noncomputable section
namespace LightDeflection.LateSettle
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.PulseFlyby (Flight shot project energy moment turn)
open LightDeflection.OpticalReflection (wave screen regularWave)
open LightDeflection.BondCancellation (skew storage finalPair readChange)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

abbrev Rule := Run → ℝ → ℕ → CubicSite → CubicSite → ℝ
/-- Time-diagonal antisymmetric product on a bond, unrelated to particle spin. -/
def diagonal : Rule := fun r s => skew (wave r s)
def storeLayer : Rule := fun r s => storage (wave r s)
abbrev hist := BondCancellation.first

variable (f : Flight)

/-- A moving aperture. Distant bonds contribute exactly zero up through n. -/
def raw (g : Rule) (n : ℕ) (t : ℤ) := readChange (shot f n) t g

private theorem wide (g : Rule) (n : ℕ) (t : ℤ) (s : ℝ)
    (zero : ∀ i ∉ reach f.run.A (n+1), ∀ j u, g f.run u n i j = 0) :
    raw f g n t s =
      Flyby.plane (reach f.run.A (n+1+1)) t (Flyby.offset f.b) (fun i d =>
        c19Weight d * (g f.run s n i (nb i d) - g f.run 0 n i (nb i d))) := by
  unfold raw readChange Flyby.plane
  apply Finset.sum_subset (reachMono f.run.A (Nat.le_succ (n+1)))
  intro i _ hi
  simp [shot,zero i hi]

private theorem off (n : ℕ) (i : CubicSite) (hi : i ∉ reach f.run.A (n+1))
    (j : CubicSite) (u : ℝ) :
    diagonal f.run u n i j = 0 ∧ hist f.run u n i j = 0 := by
  have e (k : ℕ) (hk : k ≤ n) : diagonal f.run u k i j = 0 := by
    obtain ⟨a,b⟩ := Carrier.silent f.run u hi k (hk.trans (Nat.le_succ n))
    simp [diagonal,BondCancellation.skew,wave,a,b,dotR]
  refine ⟨e n le_rfl,Finset.sum_eq_zero ?_⟩
  intro k hk
  have lt := Finset.mem_range.mp hk
  have w := BondCancellation.step f.run u k i j
  change diagonal f.run u (k+1) i j = diagonal f.run u k i j + _ at w
  rw [e (k+1) lt,e k lt.le,zero_add] at w
  rw [← w,mul_zero]

theorem rawStep (n : ℕ) (t : ℤ) (s : ℝ) :
    raw f hist (n+1) t s = raw f hist n t s +
      (n + 1/2 : ℝ) * (raw f diagonal (n+1) t s - raw f diagonal n t s) := by
  rw [wide f hist n t s (fun i h j u => (off f n i h j u).2),
    wide f diagonal n t s (fun i h j u => (off f n i h j u).1)]
  simp only [raw,readChange,OpticalReflection.screen,shot,Flyby.plane,← Finset.sum_sub_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
  split
  · simp only [hist,BondCancellation.first,Finset.sum_range_succ,diagonal,BondCancellation.step]
    ring
  · ring

theorem diagonalDiff (n : ℕ) (t : ℤ) : DifferentiableAt ℝ (raw f diagonal n t) 0 := by
  unfold raw readChange Flyby.plane
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro d _
  split
  · simp only [diagonal,BondCancellation.skew,dotR,shot]
    have a := regularWave f.run n i
    have b := regularWave f.run (n+1) i
    have c := regularWave f.run n (nb i d)
    have e := regularWave f.run (n+1) (nb i d)
    fun_prop
  · exact differentiableAt_const _

theorem histDiff (n : ℕ) (t : ℤ) : DifferentiableAt ℝ (raw f hist n t) 0 := by
  induction n with
  | zero =>
    rw [show raw f hist 0 t = fun _ => 0 by
      funext s; simp [raw,readChange,shot,hist,BondCancellation.first,Flyby.plane]]
    exact differentiableAt_const _
  | succ n ih =>
    rw [funext (rawStep f n t)]
    exact ih.add (((diagonalDiff f (n+1) t).sub (diagonalDiff f n t)).const_mul _)

def weak (g : Rule) (n : ℕ) (t : ℤ) := deriv (raw f g n t) 0

theorem weakStep (n : ℕ) (t : ℤ) :
    weak f hist (n+1) t = weak f hist n t +
      (n+1/2 : ℝ) * (weak f diagonal (n+1) t - weak f diagonal n t) := by
  have d := (histDiff f n t).hasDerivAt.fun_add
    (((diagonalDiff f (n+1) t).hasDerivAt.fun_sub (diagonalDiff f n t).hasDerivAt).const_mul
      (n+1/2 : ℝ))
  rw [← funext (rawStep f n t)] at d
  exact d.deriv

theorem decomposition (n : ℕ) (t : ℤ) :
    moment f n t = weak f storeLayer n t + n * weak f diagonal n t - weak f hist n t := by
  have d : HasDerivAt (BondCancellation.signal (shot f n) t) (moment f n t) 0 := by
    rw [PulseFlyby.nativeMoment,show BondCancellation.signal (shot f n) t = _ from
      funext (BondCancellation.planeLaw (shot f n) t)]
    exact (OpticalReflection.netSlope (shot f n) t).sub_const
      (Carrier.net f.run 0 n t (Flyby.offset f.b))
  have e : raw f storeLayer n t = fun s =>
      BondCancellation.signal (shot f n) t s + raw f hist n t s - n * raw f diagonal n t s := by
    funext s
    rw [BondCancellation.timeMoment]
    unfold raw
    rw [sub_add_cancel]
    simp only [readChange,Flyby.plane,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    split
    · simp only [storeLayer,finalPair,diagonal,shot]
      ring
    · ring
  have a := ((d.fun_add (histDiff f n t).hasDerivAt).fun_sub
    ((diagonalDiff f n t).hasDerivAt.const_mul (n:ℝ))).deriv
  rw [← e] at a
  unfold weak
  rw [a]
  ring

/-- Compare histories with the four control energies at N held fixed.
A new observation cut recalculates all four. -/
def readAt (N : ℕ) (c : ℝ) (g : Rule) (n : ℕ) :=
  c * project f (fun t => weak f g n t / energy f N t)

theorem projectedStep (N : ℕ) (c : ℝ) (n : ℕ) :
    readAt f N c hist (n+1) = readAt f N c hist n +
      (n+1/2 : ℝ) * (readAt f N c diagonal (n+1) - readAt f N c diagonal n) := by
  simp only [readAt,PulseFlyby.project,weakStep]
  ring

theorem exactTurn (N : ℕ) (c : ℝ) :
    c * turn f N = readAt f N c storeLayer N + N * readAt f N c diagonal N -
      readAt f N c hist N := by
  change c * project f (fun t => moment f N t / energy f N t) = _
  simp only [readAt,PulseFlyby.project,decomposition]
  ring

/-- Backwards estimate. Each step uses the sign of the *remaining*
change, never a bound on the sum of absolute forces. -/
private theorem lower (H K : ℕ → ℝ) (N M : ℕ) (a : ℝ)
    (step : ∀ n : ℕ, H (n+1) = H n + (n+1/2 : ℝ)*(K (n+1)-K n))
    (nm : N ≤ M) (floor : ∀ k, N ≤ k → k ≤ M → a ≤ H k) :
    a ≤ H N + N*(K M-K N) := by
  have aux (k : ℕ) (km : k ≤ M) : N ≤ k → a ≤ H k + k*(K M-K k) := by
    induction km using Nat.decreasingInduction with
    | self => intro nk; simpa using floor M nk le_rfl
    | of_succ k h ih =>
      intro nk
      have next := ih (Nat.le_succ_of_le nk)
      push_cast at next
      by_cases sign : K k ≤ K M
      · exact (floor k nk h.le).trans (le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr sign)))
      · by_cases up : K (k+1) ≤ K M
        · have nonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr up)
          linarith only [step k,floor (k+1) (Nat.le_succ_of_le nk) h,sign,up,nonneg]
        · linarith only [next,step k,up,sign]
  exact aux N nm le_rfl

/-- The signed force averages stay in the closed interval spanned by the
history. No loss proportional to the length of the record. -/
theorem envelope (N M : ℕ) (c lo hi : ℝ) (nm : N ≤ M)
    (band : ∀ k, N ≤ k → k ≤ M → readAt f N c hist k ∈ Set.Icc lo hi) :
    readAt f N c storeLayer N + N * readAt f N c diagonal M - c * turn f N ∈
      Set.Icc lo hi := by
  have a := lower _ _ N M lo (projectedStep f N c) nm (fun k l u => (band k l u).1)
  have b := lower (fun k => -readAt f N c hist k) (fun k => -readAt f N c diagonal k)
    N M (-hi) (by intro k; rw [projectedStep]; ring) nm
    (fun k l u => neg_le_neg (band k l u).2)
  rw [exactTurn]
  constructor <;> linarith only [a,b]

/-- Reciprocal half-step weights for the force history. -/
def w (k : ℕ) : ℝ := k + 1/2
def weight (k : ℕ) := 1 / w k - 1 / w (k+1)

theorem origin (N : ℕ) (c : ℝ) :
    readAt f N c diagonal 0 = 0 ∧ readAt f N c hist 0 = 0 := by
  have a (t : ℤ) : raw f diagonal 0 t = fun _ => 0 := by
    funext s
    simp [raw,readChange,shot,Flyby.plane,diagonal,BondCancellation.skew,
      OpticalReflection.fixedStart f.run s 0 (.inl rfl),
      OpticalReflection.fixedStart f.run s 1 (.inr rfl)]
  have b (t : ℤ) : raw f hist 0 t = fun _ => 0 := by
    funext s
    simp [raw,readChange,shot,Flyby.plane,hist,BondCancellation.first]
  simp [readAt,PulseFlyby.project,weak,a,b]

def partialForce (H : ℕ → ℝ) (M : ℕ) :=
  ∑ k ∈ Finset.range M, weight k * H (k+1)

/-- The last diagonal term is determined by signed history alone. -/
theorem recover (N : ℕ) (c : ℝ) (M : ℕ) :
    readAt f N c diagonal M = partialForce (readAt f N c hist) M +
      readAt f N c hist M / w M := by
  induction M with
  | zero => simp [partialForce,(origin f N c).1,(origin f N c).2]
  | succ M ih =>
    have e : (readAt f N c hist (M+1) - readAt f N c hist M) / w M =
        readAt f N c diagonal (M+1) - readAt f N c diagonal M := by
      rw [projectedStep,add_sub_cancel_left,w,mul_div_cancel_left₀]
      positivity
    unfold partialForce at *
    rw [Finset.sum_range_succ,weight]
    linear_combination ih - e

theorem interaction (N : ℕ) (c : ℝ) :
    c * turn f N = readAt f N c storeLayer N +
      N * partialForce (readAt f N c hist) N - readAt f N c hist N / (2*N+1) := by
  rw [exactTurn,recover]
  unfold w
  field_simp
  ring


theorem weightPos (k : ℕ) : 0 ≤ weight k := by
  unfold weight w
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith

theorem growing : Tendsto w atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro n
  unfold w
  linarith

theorem massTwo : HasSum weight 2 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg weightPos]
  have t : Tendsto (fun n => (2:ℝ) - 1 / w n) atTop (𝓝 (2-0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop growing)
  rw [sub_zero] at t
  refine t.congr (fun n => ?_)
  unfold weight
  rw [Finset.sum_range_sub' (fun k => 1 / w k)]
  norm_num [w]

def drift (H : ℕ → ℝ) := ∑' k : ℕ, weight k * H (k+1)

/-- Even a bounded oscillatory history determines a unique residual.
Only the signed projected first moment has to be bounded. -/
theorem residual (N : ℕ) (c B : ℝ) (hb : ∀ k, |readAt f N c hist k| ≤ B) :
    Tendsto (readAt f N c diagonal) atTop (𝓝 (drift (readAt f N c hist))) := by
  let H := readAt f N c hist
  have s : Summable (fun k => weight k * H (k+1)) := by
    apply (massTwo.summable.mul_right B).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weightPos k)]
    exact mul_le_mul_of_nonneg_left (hb (k+1)) (weightPos k)
  have zero : Tendsto (fun k => H k / w k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((tendsto_const_nhds (x := -B)).div_atTop growing)
      ((tendsto_const_nhds (x := B)).div_atTop growing) ?_ ?_
    · exact fun k => div_le_div_of_nonneg_right (abs_le.mp (hb k)).1 (by unfold w; positivity)
    · exact fun k => div_le_div_of_nonneg_right (abs_le.mp (hb k)).2 (by unfold w; positivity)
  have h := s.hasSum.tendsto_sum_nat.add zero
  rw [add_zero] at h
  exact h.congr (fun k => (recover f N c k).symm)

/-- The residual can have either sign. Once the signed force history is
bounded, the error in replacing it by its late band has factor one. -/
theorem driftBound (N : ℕ) (c lo hi B : ℝ) (hb : ∀ k, |readAt f N c hist k| ≤ B)
    (band : ∀ k, N ≤ k → readAt f N c hist k ∈ Set.Icc lo hi) :
    readAt f N c storeLayer N + N * drift (readAt f N c hist) - c * turn f N ∈
      Set.Icc lo hi := by
  have t := (((residual f N c B hb).const_mul (N:ℝ)).const_add
    (readAt f N c storeLayer N)).sub_const (c * turn f N)
  apply isClosed_Icc.mem_of_tendsto t
  filter_upwards [eventually_ge_atTop N] with M h
  exact envelope f N M c lo hi h (fun k l _ => band k l)

def HistoryBand (N : ℕ) (c lo hi : ℝ) : Prop :=
  let H := readAt f N c hist
  (∃ B, ∀ k, |H k| ≤ B) ∧ ∀ k, N ≤ k →
    readAt f N c storeLayer N + N * drift H - H k ∈ Set.Icc lo hi

theorem fromForces {N : ℕ} {c lo hi : ℝ} (w : HistoryBand f N c lo hi) :
    c * turn f N ∈ Set.Icc lo hi := by
  obtain ⟨⟨B,hB⟩,band⟩ := w
  let x := readAt f N c storeLayer N + N * drift (readAt f N c hist)
  have d := driftBound f N c (x-hi) (x-lo) B hB (by
    intro k nk
    obtain ⟨l,r⟩ := band k nk
    unfold x
    constructor <;> linarith only [l,r])
  unfold x at d
  constructor <;> linarith only [d.1,d.2]

/-- Two later samples may come in either order. They need only bracket
zero up to ε, so even a small one-sided tail is allowed. -/
def Window (N : ℕ) (c lo hi ε : ℝ) : Prop :=
  ∃ u v : ℕ, N ≤ u ∧ N ≤ v ∧
    N * readAt f N c diagonal u ≤ ε ∧ -ε ≤ N * readAt f N c diagonal v ∧
    ∀ k, N ≤ k → k ≤ max u v →
      readAt f N c storeLayer N - readAt f N c hist k ∈ Set.Icc lo hi

theorem trap {N : ℕ} {c lo hi ε : ℝ} (w : Window f N c lo hi ε) :
    c * turn f N ∈ Set.Icc (lo-ε) (hi+ε) := by
  obtain ⟨u,v,nu,nv,a,b,band⟩ := w
  have input (k : ℕ) (nk : N ≤ k) (km : k ≤ max u v) :
      readAt f N c hist k ∈ Set.Icc (readAt f N c storeLayer N - hi)
        (readAt f N c storeLayer N - lo) := by
    obtain ⟨l,r⟩ := band k nk km
    constructor <;> linarith only [l,r]
  have x := envelope f N u c _ _ nu
    (fun k l h => input k l (h.trans (le_max_left _ _)))
  have y := envelope f N v c _ _ nv
    (fun k l h => input k l (h.trans (le_max_right _ _)))
  constructor
  · linarith only [b,y.2]
  · linarith only [a,x.1]

open RefinedFlight (cut mesh)
open RadarMatch (Aligned clock)
variable (p : Aligned)

def factor (n : ℕ) := (latticeRadius (clock p.r) / mu) / mesh n
def observed := FlightAudit.scaled p.record cut mesh (latticeRadius (clock p.r))

/-- Bounds on fields alone in refinement-first order. No measured turn
or sign appears in the hypotheses. -/
def FieldBand (lo hi : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
    PulseFlyby.measurable (p.record n) (cut n T) ∧
    (Window (p.record n) (cut n T) (factor p n) (lo-ε) (hi+ε) ε ∨
     HistoryBand (p.record n) (cut n T) (factor p n) (lo-ε) (hi+ε))

theorem bounds {lo hi : ℝ} (w : FieldBand p lo hi) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      observed p T n ∈ Set.Icc (lo-ε) (hi+ε) := by
  filter_upwards [w (ε/2) (half_pos he)] with T hT
  filter_upwards [hT] with n hn
  rw [show observed p T n = factor p n * turn (p.record n) (cut n T) by
    unfold observed FlightAudit.scaled factor; ring]
  rcases hn.2 with win|history
  · obtain ⟨l,r⟩ := trap _ win
    constructor <;> linarith only [l,r]
  · obtain ⟨l,r⟩ := fromForces _ history
    constructor <;> linarith only [l,r,he]

/-- Direct LateControl, without presupposing that a fixed-time refinement
limit exists. Both observations use their own control energies. -/
theorem settling {L : ℝ} (w : FieldBand p L L) :
    FlightAudit.LateControl p.record cut mesh (latticeRadius (clock p.r)) := by
  intro ε he
  have pos : 0 < ε/3 := by positivity
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((bounds p w _ pos).and (w _ pos))
  refine ⟨max R 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  intro T hT U tu
  have rt := (le_max_left R 1).trans hT
  obtain ⟨t,x⟩ := hR T rt
  obtain ⟨u,y⟩ := hR U (rt.trans tu)
  filter_upwards [t,x,u,y] with n ht hx hu hy
  have mono := RefinedFlight.cutMono n tu
  refine ⟨mono,hx.1,hy.1,?_⟩
  rw [← FlightAudit.lateEq T U n mono hx.1 hy.1]
  change |observed p U n - observed p T n| < ε
  exact abs_lt.mpr (by constructor <;> linarith only [ht.1,ht.2,hu.1,hu.2,he])

/-- Pass a field interval through refinement, then completion of the
pulse. The radius remains fixed. -/
theorem complete {lo hi : ℝ} {y : ℝ → ℝ} {L : ℝ}
    (w : FieldBand p lo hi)
    (fine : ∀ᶠ T in atTop, Tendsto (observed p T) atTop (𝓝 (y T)))
    (done : Tendsto y atTop (𝓝 L)) : L ∈ Set.Icc lo hi := by
  have approx (ε : ℝ) (he : 0 < ε) : L ∈ Set.Icc (lo-ε) (hi+ε) := by
    apply isClosed_Icc.mem_of_tendsto done
    filter_upwards [bounds p w _ he,fine] with T h d
    exact isClosed_Icc.mem_of_tendsto d h
  constructor
  · by_contra! bad
    linarith only [(approx _ (half_pos (sub_pos.mpr bad))).1,bad]
  · by_contra! bad
    linarith only [(approx _ (half_pos (sub_pos.mpr bad))).2,bad]

theorem value {L : ℝ} {y : ℝ → ℝ} (w : FieldBand p L L)
    (fine : ∀ᶠ T in atTop, Tendsto (observed p T) atTop (𝓝 (y T))) :
    Tendsto y atTop (𝓝 L) := by
  obtain ⟨x,d⟩ := ((FlightAudit.sharp RefinedFlight.cutMono fine).mp (settling p w)).2
  have h := complete p w fine d
  rwa [le_antisymm h.1 h.2]

/-- If the two field bounds approach the same number at large measured
impact, they force the coefficient along this family. The existence
of the outer limit is a conclusion. -/
theorem coefficient {P : ℕ → Aligned} {lo hi : ℝ → ℝ} {L : ℕ → ℝ}
    {y : ℕ → ℝ → ℝ} {C : ℝ}
    (far : Tendsto (fun i => latticeRadius (clock (P i).r)) atTop atTop)
    (fields : ∀ᶠ i in atTop, FieldBand (P i)
      (lo (latticeRadius (clock (P i).r))) (hi (latticeRadius (clock (P i).r))))
    (fine : ∀ᶠ i in atTop, ∀ᶠ T in atTop, Tendsto (observed (P i) T) atTop (𝓝 (y i T)))
    (done : ∀ᶠ i in atTop, Tendsto (y i) atTop (𝓝 (L i)))
    (lowerLimit : Tendsto lo atTop (𝓝 C)) (upperLimit : Tendsto hi atTop (𝓝 C)) :
    Tendsto L atTop (𝓝 C) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lowerLimit.comp far) (upperLimit.comp far)
  · filter_upwards [fields,fine,done] with i h u v
    exact (complete (P i) h u v).1
  · filter_upwards [fields,fine,done] with i h u v
    exact (complete (P i) h u v).2

#print axioms interaction
#print axioms residual
#print axioms fromForces
#print axioms settling
#print axioms value
#print axioms coefficient

end LightDeflection.LateSettle
