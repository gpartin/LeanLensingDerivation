import LightDeflection.BondCancellation
import LightDeflection.Point

noncomputable section
namespace LightDeflection.FlightAudit
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.PulseFlyby

/- Audit applications for the optical measurement. No model of probe motion.
   These checks use the existing flight, including its own support at each cut. -/

/-- Data added during [N,N+k), with the OLD center and the NEW energy. -/
def late (f : Flight) (N k : ℕ) (t : ℤ) :=
  (∑ l ∈ Finset.range k, Passage.correction f.run f.b t
    (PulseFlyby.center f N t) (N+l)) / PulseFlyby.energy f (N+k) t

/-- Existing finite force formula supplies the numerator without a joint sample. -/
example (f : Flight) (N : ℕ) (t : ℤ) :
    HasDerivAt (fun s =>
      BondCancellation.readChange (shot f N) t BondCancellation.finalPair s -
      BondCancellation.readChange (shot f N) t BondCancellation.first s)
      (PulseFlyby.moment f N t) 0 := by
  simp_rw [← BondCancellation.timeMoment]
  rw [nativeMoment]
  have h := (OpticalReflection.netSlope (shot f N) t).sub_const
    (Carrier.net f.run 0 N t (Flyby.offset f.b))
  rw [show BondCancellation.signal (shot f N) t = _ from
    funext (BondCancellation.planeLaw (shot f N) t)]
  exact h

/-- Changing source coordinates contributes exactly one factor of 1/h. -/
example (f : Flight) (N : ℕ) (ok : PulseFlyby.measurable f N)
    (h : ℝ) (_hh : 0 < h) :
    HasDerivAt (fun σ : ℝ => Joint.inward (shot f N) (PulseFlyby.initial f N ok)
      (finalSpan f N ok) (σ/h)) (PulseFlyby.turn f N / h) 0 := by
  have scale := (hasDerivAt_id' (0:ℝ)).div_const h
  have d := PulseFlyby.derivative f N ok
  have e : HasDerivAt (Joint.inward (shot f N) (PulseFlyby.initial f N ok)
      (finalSpan f N ok)) (PulseFlyby.turn f N) ((fun σ : ℝ => σ/h) 0) := by
    simpa only [zero_div] using d
  simpa only [Function.comp_def, mul_one_div] using e.comp 0 scale

/-- Endpoint positivity suffices, even if an intermediate cumulative energy vanishes. -/
theorem twoCuts (f : Flight) (N k : ℕ) (p : PulseFlyby.measurable f N)
    (q : PulseFlyby.measurable f (N+k)) :
    PulseFlyby.turn f (N+k) - PulseFlyby.turn f N =
      PulseFlyby.project f (late f N k) := by
  have e (t : ℤ) (ht : onPath f t) :
      PulseFlyby.center f (N+k) t - PulseFlyby.center f N t = late f N k t :=
    Passage.lateShiftLaw f.run f.b t N k (p t ht).ne' (q t ht).ne'
  unfold PulseFlyby.turn
  rw [← projectSub]
  simp only [PulseFlyby.project,e f.a (.inl rfl),e f.c (.inr (.inl rfl)),
    e f.d (.inr (.inr (.inl rfl))),e f.e (.inr (.inr (.inr rfl)))]

/-- Proposed output for ONE specified refinement family and physical impact.
This is a proposition, not a proof. See the audit for required input geometry. -/
def LateControl (f : ℕ → Flight) (cut : ℕ → ℝ → ℕ) (h : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ U : ℝ, T ≤ U →
    ∀ᶠ n in atTop,
      let N := cut n T
      let M := cut n U
      N ≤ M ∧ PulseFlyby.measurable (f n) N ∧ PulseFlyby.measurable (f n) M ∧
        |(b / mu) * (PulseFlyby.project (f n) (late (f n) N (M-N)) / h n)| < ε

/-- Readings use the profile's mesh scale h and physical impact b. -/
def scaled (f : ℕ → Flight) (cut : ℕ → ℝ → ℕ) (h : ℕ → ℝ) (b T : ℝ) (n : ℕ) :=
  (b / mu) * (PulseFlyby.turn (f n) (cut n T) / h n)

variable {f : ℕ → Flight} {cut : ℕ → ℝ → ℕ} {h : ℕ → ℝ} {b : ℝ}

theorem lateEq (T U : ℝ) (n : ℕ) (m : cut n T ≤ cut n U)
    (p : PulseFlyby.measurable (f n) (cut n T)) (q : PulseFlyby.measurable (f n) (cut n U)) :
    scaled f cut h b U n - scaled f cut h b T n =
      (b / mu) * (PulseFlyby.project (f n)
        (late (f n) (cut n T) (cut n U - cut n T)) / h n) := by
  have v := twoCuts (f n) (cut n T) (cut n U - cut n T) p (by rwa [Nat.add_sub_of_le m])
  rw [Nat.add_sub_of_le m] at v
  rw [scaled,scaled,← mul_sub,← sub_div,v]

/-- Audit only. If fixed-time refinement is available at late times, the requested
estimate asks exactly for valid late readings and convergence of the signed angle. -/
theorem sharp {y : ℝ → ℝ} (mono : ∀ n, Monotone (cut n))
    (refineAt : ∀ᶠ T in atTop, Tendsto (scaled f cut h b T) atTop (𝓝 (y T))) :
    LateControl f cut h b ↔
      (∀ᶠ T in atTop, ∀ᶠ n in atTop, PulseFlyby.measurable (f n) (cut n T)) ∧
      ∃ L, Tendsto y atTop (𝓝 L) := by
  constructor
  · intro law
    constructor
    · obtain ⟨R,_,w⟩ := law 1 one_pos
      filter_upwards [eventually_ge_atTop R] with T hT
      filter_upwards [w T hT T le_rfl] with n hn
      exact hn.2.1
    · apply cauchySeq_tendsto_of_complete
      rw [Metric.cauchySeq_iff]
      intro ε he
      obtain ⟨R,_,w⟩ := law (ε/2) (half_pos he)
      obtain ⟨S,l⟩ := eventually_atTop.1 refineAt
      have cmp (T U : ℝ) (a : max R S ≤ T) (d : T ≤ U) : Dist.dist (y U) (y T) < ε := by
        rw [Real.dist_eq]
        have t := ((l U ((le_max_right R S).trans (a.trans d))).sub
          (l T ((le_max_right R S).trans a))).abs
        apply lt_of_le_of_lt (le_of_tendsto t ?_) (half_lt_self he)
        filter_upwards [w T ((le_max_left R S).trans a) U d] with n hn
        change |scaled f cut h b U n - scaled f cut h b T n| ≤ ε / 2
        rw [lateEq T U n hn.1 hn.2.1 hn.2.2.1]
        exact hn.2.2.2.le
      refine ⟨max R S,fun T a U d => ?_⟩
      rcases le_total T U with z | z
      · rw [dist_comm]; exact cmp T U a z
      · exact cmp U T d z
  · rintro ⟨ready,L,l⟩ ε he
    obtain ⟨R,r⟩ := eventually_atTop.1 (refineAt.and (ready.and
      (l.eventually (Metric.ball_mem_nhds L (half_pos he)))))
    refine ⟨max R 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
    intro T hT U d
    obtain ⟨x,p,m⟩ := r T ((le_max_left _ _).trans hT)
    obtain ⟨z,q,v⟩ := r U ((le_max_left _ _).trans (hT.trans d))
    have k : |y U - y T| < ε := by
      rw [← Real.dist_eq]
      exact lt_of_le_of_lt (dist_triangle_right _ _ L)
        ((add_lt_add (Metric.mem_ball.mp v) (Metric.mem_ball.mp m)).trans_eq (add_halves _))
    filter_upwards [p,q,((z.sub x).abs.eventually (gt_mem_nhds k))] with n u w e
    refine ⟨mono n d,u,w,?_⟩
    rw [← lateEq T U n (mono n d) u w]
    exact e

#print axioms twoCuts
#print axioms sharp
end LightDeflection.FlightAudit
