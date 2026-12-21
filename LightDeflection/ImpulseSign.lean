import LightDeflection.ImpulseBudget
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (L : Window) (j : CubicSite) (s : ℝ) (t : ℤ)

def totalPower := ∑' n, powerStep L j s t n
def totalSide := ∑' n, sideStep L j s t n
def rest (w : Bond) (N : ℕ) := ∑' n, layerBudget L j s t w (N+n)

structure ControlledPlane : Prop where
  power : Summable (layerBudget L j s t mass)
  side : Summable (layerBudget L j s t (offset (lateral j)))

def closeTo (N : ℕ) (p m : ℝ) :=
  |p - collected L j N t mass s| ≤ rest L j s t mass N ∧
  |m - contrast L j N t s| ≤ rest L j s t (offset (lateral j)) N

theorem allLater (c : ControlledPlane L j s t) (N : ℕ) :
    (∀ k, closeTo L j s t N (collected L j (N+k) t mass s) (contrast L j (N+k) t s)) ∧
    closeTo L j s t N (totalPower L j s t) (totalSide L j s t) := by
  have p := tailControl (powerBound L j s t) c.power N
  have m := tailControl (sideBound L j s t) c.side N
  simp only [fun n => (allSteps L j s t n).1] at p
  simp only [fun n => (allSteps L j s t n).2] at m
  exact ⟨fun k => ⟨p.1 k,m.1 k⟩,p.2,m.2⟩

theorem completeReadout (c : ControlledPlane L j s t) :
    Tendsto (fun N => collected L j N t mass s) atTop (𝓝 (totalPower L j s t)) ∧
    Tendsto (fun N => contrast L j N t s) atTop (𝓝 (totalSide L j s t)) := by
  have p := c.power.of_norm_bounded (f:=powerStep L j s t)
    (fun n => by rw [Real.norm_eq_abs]; exact powerBound L j s t n)
  have m := c.side.of_norm_bounded (f:=sideStep L j s t)
    (fun n => by rw [Real.norm_eq_abs]; exact sideBound L j s t n)
  exact ⟨p.hasSum.tendsto_sum_nat.congr (fun n => (allSteps L j s t n).1),
    m.hasSum.tendsto_sum_nat.congr (fun n => (allSteps L j s t n).2)⟩

/-- Compare both centers to the same lateral coordinate z. -/
def uncertainty (z : ℝ) (N : ℕ) :=
  rest L j s t (offset (lateral j)) N + |z| * rest L j s t mass N

theorem intervalTest {N : ℕ} {p m : ℝ} (z : ℝ)
    (h : closeTo L j s t N p m)
    (bright : rest L j s t mass N < collected L j N t mass s) :
    0 < p ∧ |(m-z*p) - (contrast L j N t s - z*collected L j N t mass s)| ≤
      uncertainty L j s t z N := by
  refine ⟨by linarith only [(abs_le.mp h.1).1,bright],?_⟩
  rw [show m-z*p-(contrast L j N t s-z*collected L j N t mass s) =
    (m-contrast L j N t s)-z*(p-collected L j N t mass s) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add h.2 (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _))

variable (N : ℕ) (z : ℝ)
structure Separated : Prop where
  nearPower : rest L j s 2 mass N < collected L j N 2 mass s
  farPower : rest L j s 4 mass N < collected L j N 4 mass s
  nearSide : uncertainty L j s 2 z N < contrast L j N 2 s - z*collected L j N 2 mass s
  farSide : uncertainty L j s 4 z N < z*collected L j N 4 mass s - contrast L j N 4 s

theorem separation (h : Separated L j s N z) {p q a b : ℝ}
    (x : closeTo L j s 2 N p a) (y : closeTo L j s 4 N q b) :
    0 < p ∧ 0 < q ∧ (b/q - a/p)/2 < 0 := by
  obtain ⟨u,hu⟩ := intervalTest L j s 2 z x h.nearPower
  obtain ⟨v,hv⟩ := intervalTest L j s 4 z y h.farPower
  have l : z < a/p := (lt_div_iff₀ u).mpr (by linarith only [(abs_le.mp hu).1,h.nearSide])
  have r : b/q < z := (div_lt_iff₀ v).mpr (by linarith only [(abs_le.mp hv).2,h.farSide])
  exact ⟨u,v,div_neg_of_neg_of_pos (sub_neg.mpr (r.trans l)) (by norm_num)⟩

def finalDirection := (totalSide L j s 4 / totalPower L j s 4 -
    totalSide L j s 2 / totalPower L j s 2)/2

theorem throughPulse (a : ControlledPlane L j s 2) (b : ControlledPlane L j s 4)
    (h : Separated L j s N z) :
    (∀ k, 0 < collected L j (N+k) 2 mass s ∧ 0 < collected L j (N+k) 4 mass s ∧
      (reading L j (N+k) 2).secant (reading L j (N+k) 4) 2 s < 0) ∧
    0 < totalPower L j s 2 ∧ 0 < totalPower L j s 4 ∧
    finalDirection L j s < 0 ∧
    Tendsto (fun n => (reading L j n 2).secant (reading L j n 4) 2 s) atTop
      (𝓝 (finalDirection L j s)) := by
  have x := allLater L j s 2 a N
  have y := allLater L j s 4 b N
  obtain ⟨p,q,d⟩ := separation L j s N z h x.2 y.2
  have u := completeReadout L j s 2 a
  have v := completeReadout L j s 4 b
  exact ⟨fun k => separation L j s N z h (x.1 k) (y.1 k),p,q,d,
    ((v.2.div v.1 q.ne').sub (u.2.div u.1 p.ne')).div_const 2⟩


theorem restGone {w : Bond} (h : Summable (layerBudget L j s t w)) :
    Tendsto (rest L j s t w) atTop (𝓝 0) := by
  let f := layerBudget L j s t w
  have u := h.hasSum.tendsto_sum_nat.const_sub (∑' n, f n)
  change Tendsto (fun N => (∑' n, f n) - ∑ n ∈ Finset.range N, f n) atTop
    (𝓝 ((∑' n, f n) - ∑' n, f n)) at u
  rw [sub_self] at u
  apply u.congr
  intro k
  have a : (∑ n ∈ Finset.range k, f n) + ∑' n, f (n+k) = ∑' n, f n :=
    h.sum_add_tsum_nat_add k
  change (∑' n, f n) - _ = ∑' n, f (k+n)
  rw [← a,add_sub_cancel_left]
  simp only [Nat.add_comm k]

theorem uncertaintyGone (c : ControlledPlane L j s t) :
    Tendsto (fun n => uncertainty L j s t z n) atTop (𝓝 0) := by
  simpa only [uncertainty,mul_zero,add_zero] using (restGone L j s t c.side).add
    ((restGone L j s t c.power).const_mul |z|)

/-- Under the square summability hypotheses no strict limiting inward
direction can evade the finite margin test forever. -/
theorem exactTest (a : ControlledPlane L j s 2) (b : ControlledPlane L j s 4)
    (p : 0 < totalPower L j s 2) (q : 0 < totalPower L j s 4) :
    finalDirection L j s < 0 ↔ ∃ n r, Separated L j s n r := by
  have below {u v : ℕ → ℝ} {x y : ℝ} (a₁ : Tendsto u atTop (𝓝 x))
      (a₂ : Tendsto v atTop (𝓝 y)) (ab : x < y) : ∀ᶠ n in atTop, u n < v n := by
    filter_upwards [(a₂.sub a₁).eventually_const_lt (sub_pos.mpr ab)] with n hn
    exact sub_pos.mp hn
  constructor
  · intro neg
    rw [finalDirection,div_lt_iff₀ (by norm_num : (0:ℝ)<2),zero_mul,sub_neg] at neg
    obtain ⟨r,l,u⟩ := exists_between neg
    have x := completeReadout L j s 2 a
    have y := completeReadout L j s 4 b
    have sa := x.2.sub (x.1.const_mul r)
    have sb := (y.1.const_mul r).sub y.2
    have ea := below (restGone L j s 2 a.power) x.1 p
    have eb := below (restGone L j s 4 b.power) y.1 q
    have ca := below (uncertaintyGone L j s 2 r a) sa
      (sub_pos.mpr ((lt_div_iff₀ p).mp u))
    have cb := below (uncertaintyGone L j s 4 r b) sb
      (sub_pos.mpr ((div_lt_iff₀ q).mp l))
    obtain ⟨n,ha,hb,hc,hd⟩ := (ea.and (eb.and (ca.and cb))).exists
    exact ⟨n,r,ha,hb,hc,hd⟩
  · rintro ⟨n,r,h⟩
    exact (throughPulse L j s n r a b h).2.2.2.1


theorem rawSecant (n : ℕ) :
    (reading raw j n 2).secant (reading raw j n 4) 2 s =
    (Carrier.detector (setup j) (tandemSymmetry j) n 2).secant
      (Carrier.detector (setup j) (tandemSymmetry j) n 4) 2 s := by
  simp only [Aperture.Reading.secant,Aperture.Reading.centerAt,reading,fromForces,
    unfiltered,Carrier.detector]

/-- Earlier external finite inequalities remain explicit premises.
They concern the raw detector only. -/
theorem reversalBarrier
    (pos : ∀ n ∈ ({30,31} : Finset ℕ), ∀ r ∈ ({2,4} : Finset ℤ),
      0 < Carrier.net (setup j) 0 n r mass)
    (a : (Carrier.detector (setup j) (tandemSymmetry j) 30 2).response
      (Carrier.detector (setup j) (tandemSymmetry j) 30 4) 2 < 0)
    (c : 0 < (Carrier.detector (setup j) (tandemSymmetry j) 31 2).response
      (Carrier.detector (setup j) (tandemSymmetry j) 31 4) 2) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      (reading raw j 30 2).secant (reading raw j 30 4) 2 u < 0 ∧
      0 < (reading raw j 31 2).secant (reading raw j 31 4) 2 u ∧
      (ControlledPlane raw j u 2 → ControlledPlane raw j u 4 →
        ∀ n r, Separated raw j u n r → 31 < n) := by
  filter_upwards [Carrier.reversal (setup j) (tandemSymmetry j) pos a c] with u h
  have e := h.2.1
  rw [← rawSecant] at e
  refine ⟨by rw [rawSecant]; exact h.1,e,?_⟩
  intro x y n r H
  by_contra! le
  have w := ((throughPulse raw j u n r x y H).1 (31-n)).2.2
  rw [Nat.add_sub_of_le le] at w
  exact (not_lt_of_ge e.le) w

end LightDeflection.Dynamic.Flyby.Modes
