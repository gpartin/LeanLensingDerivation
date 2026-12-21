import Checks.RadarMatch
import LightDeflection.PulseBalance
import LightDeflection.ForwardVisibility

noncomputable section
namespace LightDeflection.ReturnBound
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic hiding transfer
open LightDeflection.Dynamic.Flyby hiding transfer
open LightDeflection.PulseFlyby (Flight)
open LightDeflection.OpticalReflection (Estimate link transfer)
set_option maxHeartbeats 1300000

abbrev Field := Modes.Field

/-- K updates have K+2 layers. Reversing only K samples would lose both endpoints. -/
def rev (K : ℕ) (u : Field) : Field := fun n => u (K+1-n)

theorem linkRev (K n : ℕ) (h : n ≤ K) (u v : Field) (i j : CubicSite) :
    link (rev K u) (rev K v) n i j = -link u v (K-n) i j := by
  simp only [link,rev,show K+1-(n+1) = K-n by omega,show K+1-n = K-n+1 by omega]
  ring

theorem reverseTransfer (K : ℕ) (u v : Field) (i : CubicSite) (d : C19Neighbor) :
    transfer (rev K u) (rev K v) K i d = -transfer u v K i d := by
  unfold transfer
  conv_rhs => rw [← Finset.sum_range_reflect,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have := Finset.mem_range.mp hn
  rw [linkRev K n (by omega),linkRev K (n+1) (by omega),
      show K-1-n = K-(n+1) by omega,show K-(n+1)+1 = K-n by omega]
  ring

theorem splitLink (u v a b : Field) (n : ℕ) (i j : CubicSite) :
    link (u+a) (v-b) n i j + link (u-a) (v+b) n i j =
    2 * (link u v n i j - link a b n i j) := by
  simp [link,dotR,Complex.mul_re]
  ring

theorem crossed (K : ℕ) (u v : Field) (i : CubicSite) (d : C19Neighbor) :
    4 * transfer u v K i d =
      transfer (u+rev K u) (v-rev K v) K i d +
      transfer (u-rev K u) (v+rev K v) K i d := by
  have a : 4 * transfer u v K i d =
      2 * (transfer u v K i d - transfer (rev K u) (rev K v) K i d) := by
    rw [reverseTransfer]; ring
  rw [a]
  simp only [transfer,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [← mul_add,add_add_add_comm,splitLink,splitLink]
  ring

theorem basic (K : ℕ) (u v : Field) (i : CubicSite) (d : C19Neighbor) :
    Estimate (transfer u v K i d) (OpticalReflection.energy u K i d)
      (OpticalReflection.energy v K i d) := by
  unfold transfer OpticalReflection.energy
  apply Estimate.total
  intro n _
  exact ((OpticalReflection.linkBound u v n i (nb i d)).combine
    (OpticalReflection.linkBound u v (n+1) i (nb i d))).scale _

/-- Only the mixed parts of the two records contribute. -/
def evenCost (K : ℕ) (u : Field) := OpticalReflection.energy (u+rev K u) K
def oddCost (K : ℕ) (u : Field) := OpticalReflection.energy (u-rev K u) K

theorem paired (K : ℕ) (u v : Field) (i : CubicSite) (d : C19Neighbor) :
    Estimate (4 * transfer u v K i d)
      (evenCost K u i d + evenCost K v i d)
      (oddCost K v i d + oddCost K u i d) := by
  have sym (a b : Field) : transfer a b K i d = transfer b a K i d := by
    have e (n i j) : link a b n i j = link b a n i j := by
      simp [link,dotR,Complex.mul_re]; ring
    simp only [transfer,e]
  rw [crossed,sym (u-rev K u)]
  exact (basic _ _ _ _ _).combine (basic _ _ _ _ _)

def shift (u : Field) (N : ℕ) : Field := fun n => u (N+n)

theorem splitTime (u v : Field) (N K : ℕ) (i : CubicSite) (d : C19Neighbor) :
    transfer u v (N+K) i d - transfer u v N i d =
    transfer (shift u N) (shift v N) K i d := by
  simp only [transfer,Finset.sum_range_add,add_sub_cancel_left,link,shift,Nat.add_assoc]

theorem splitEnergy (u : Field) (N K : ℕ) (i : CubicSite) (d : C19Neighbor) :
    Modes.accumulated u (N+K) i d - Modes.accumulated u N i d =
    Modes.accumulated (shift u N) K i d := by
  simp only [Modes.accumulated,Finset.sum_range_add,add_sub_cancel_left,shift,Nat.add_assoc]

def control (f : Flight) := OpticalReflection.wave f.run 0
def response (f : Flight) := OpticalReflection.asymmetric (PulseFlyby.shot f 0)
def screen (f : Flight) (M : ℕ) := reach f.run.A (M+1)

theorem outside (f : Flight) (v : Field) (N : ℕ) (i : CubicSite)
    (hi : i ∉ screen f N) (d : C19Neighbor) : transfer (control f) v N i d = 0 := by
  unfold screen at hi
  rw [reach] at hi
  apply Finset.sum_eq_zero
  intro n hn
  have lt := Finset.mem_range.mp hn
  have a := Carrier.silent f.run 0 (smaller hi) n lt.le
  have b := Carrier.silent f.run 0 (smaller hi) (n+1) lt
  have c := Carrier.silent f.run 0 (around hi d) n lt.le
  have e := Carrier.silent f.run 0 (around hi d) (n+1) lt
  simp [control,OpticalReflection.wave,link,a.1,a.2,b.2,c.1,c.2,e.2,dotR]

theorem wideMoment (f : Flight) (N M : ℕ) (h : N ≤ M) (t : ℤ) :
    PulseFlyby.moment f N t =
    Flyby.plane (screen f M) t (Flyby.offset f.b) (transfer (control f) (response f) N) := by
  rw [PulseFlyby.nativeMoment]
  change Flyby.plane (screen f N) t _ (transfer (control f) (response f) N) = _
  unfold Flyby.plane
  apply Finset.sum_subset (reachMono f.run.A (Nat.succ_le_succ h))
  intro i _ hi
  simp [outside f _ N i hi]

theorem wideEnergy (f : Flight) (N M : ℕ) (h : N ≤ M) (t : ℤ) :
    PulseFlyby.energy f N t =
    Flyby.plane (screen f M) t mass (Modes.accumulated (control f) N) := by
  rw [← PulseFlyby.energyEq]
  change Flyby.plane (screen f N) t mass (Carrier.across f.run 0 N) =
    Flyby.plane (screen f M) t mass (Carrier.across f.run 0 N)
  unfold Flyby.plane
  apply Finset.sum_subset (reachMono f.run.A (Nat.succ_le_succ h))
  intro i _ hi
  have z (d) : Carrier.across f.run 0 N i d = 0 :=
    Finset.sum_eq_zero fun n hn => Carrier.offFlow _ _ hi (Finset.mem_range.mp hn) d
  simp [z]

/-- Combine all four receivers at each bond before bounding any error. -/
def agg (f : Flight) (M : ℕ) (g : Flyby.Bond) :=
  ∑ i ∈ screen f M, ∑ d, g i d

def coeff (f : Flight) (M : ℕ) (z : ℤ → ℝ) : Flyby.Bond := fun i d =>
  PulseFlyby.project f (fun t => if t ≤ depth i ∧ depth (nb i d) < t then
    z t / PulseFlyby.energy f M t else 0)

theorem integral (f : Flight) (M : ℕ) (z : ℤ → ℝ) (g : Flyby.Bond) :
    agg f M (fun i d => coeff f M z i d * g i d) =
      PulseFlyby.project f (fun t => z t *
        (Flyby.plane (screen f M) t mass g / PulseFlyby.energy f M t)) := by
  simp only [agg,coeff,PulseFlyby.project,Flyby.plane,mass,one_mul,Finset.sum_div,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  have move (P : Prop) [Decidable P] (z e x : ℝ) :
      (if P then z/e else 0) * x = z * ((if P then x else 0) / e) := by
    split <;> ring
  simp only [sub_mul,div_mul_eq_mul_div,move]

def lever (f : Flight) (M : ℕ) : Flyby.Bond := fun i d =>
  coeff f M (fun _ => 1) i d * Flyby.offset f.b i d

def corrected (f : Flight) (N K : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  PulseBalance.subtract (lever f (N+K) i d)
    (coeff f (N+K) (PulseFlyby.center f N) i d)
    (shift (control f) N) (shift (response f) N)

def row (f : Flight) (N K : ℕ) : Flyby.Bond := fun i d =>
  transfer (shift (control f) N) (corrected f N K i d) K i d

theorem onCut (f : Flight) (M L : ℕ) (h : L ≤ M) :
    agg f M (fun i d => lever f M i d * transfer (control f) (response f) L i d) =
    PulseFlyby.project f (fun t => PulseFlyby.moment f L t / PulseFlyby.energy f M t) := by
  let g : Flyby.Bond := fun i d => Flyby.offset f.b i d *
    transfer (control f) (response f) L i d
  have a (t) : Flyby.plane (screen f M) t mass g = PulseFlyby.moment f L t := by
    rw [wideMoment f L M h]
    simp [Flyby.plane,mass,g]
  have e := integral f M (fun _ => 1) g
  simp only [a,one_mul] at e
  simpa only [lever,mul_assoc,g] using e

theorem weights (f : Flight) (M L : ℕ) (h : L ≤ M) (z : ℤ → ℝ) :
    agg f M (fun i d => coeff f M z i d * Modes.accumulated (control f) L i d) =
    PulseFlyby.project f (fun t => z t * (PulseFlyby.energy f L t / PulseFlyby.energy f M t)) := by
  rw [integral]
  simp_rw [← wideEnergy f L M h]

theorem aggSub (f : Flight) (M : ℕ) (x y : Flyby.Bond) :
    agg f M (fun i d => x i d - y i d) = agg f M x - agg f M y := by
  simp only [agg,Finset.sum_sub_distrib]

theorem rows (f : Flight) (N K : ℕ) :
    agg f (N+K) (row f N K) =
    PulseFlyby.project f (FlightAudit.late f N K) := by
  have ht : N ≤ N+K := by omega
  unfold row corrected
  simp only [PulseBalance.remove,← splitTime,← splitEnergy,mul_sub]
  simp only [aggSub,onCut f (N+K) _ ht,onCut f (N+K) _ le_rfl,
    weights f (N+K) _ ht,weights f (N+K) _ le_rfl,← PulseFlyby.projectSub]
  apply congrArg (PulseFlyby.project f)
  funext t
  have sum (g : ℕ → ℝ) :
      (∑ l ∈ Finset.range K, g (N+l)) = Passage.total g (N+K) - Passage.total g N := by
    simp [Passage.total,Finset.sum_range_add]
  rw [FlightAudit.late,sum,Passage.residual,Passage.residual]
  unfold PulseFlyby.moment PulseFlyby.energy PulseFlyby.center
  ring

def unused (f : Flight) (N K : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  lever f (N+K) i d = 0 ∧ coeff f (N+K) (PulseFlyby.center f N) i d = 0

open Classical in
def plus (f : Flight) (N K : ℕ) := agg f (N+K) fun i d =>
  if unused f N K i d then 0 else
  evenCost K (shift (control f) N) i d + evenCost K (corrected f N K i d) i d

open Classical in
def minus (f : Flight) (N K : ℕ) := agg f (N+K) fun i d =>
  if unused f N K i d then 0 else
  oddCost K (corrected f N K i d) i d + oddCost K (shift (control f) N) i d

/-- No assumption of time symmetry or late clearance. The old center is
subtracted at every crossing using the *new* energy for that plane. -/
theorem turnBound (f : Flight) (N K : ℕ) (p : PulseFlyby.measurable f N)
    (q : PulseFlyby.measurable f (N+K)) :
    (4 * (PulseFlyby.turn f (N+K) - PulseFlyby.turn f N))^2 ≤
      plus f N K * minus f N K := by
  rw [FlightAudit.twoCuts f N K p q,← rows]
  apply Estimate.product
  simp only [plus,minus,agg,Finset.mul_sum]
  apply Estimate.total
  intro i _
  apply Estimate.total
  intro d _
  split
  · next h =>
    have z : row f N K i d = 0 := by
      rw [row,corrected,PulseBalance.remove,h.1,h.2]
      ring
    rw [z,mul_zero]
    exact Estimate.empty
  · exact paired K _ _ i d

/-- Even and odd costs of the control on crossing bonds only. -/
def budget (f : Flight) (N K : ℕ) (t : ℤ)
    (cost : ℕ → Field → Flyby.Bond) :=
  Flyby.plane (screen f (N+K)) t mass (cost K (shift (control f) N))

theorem selfTransfer (u : Field) (K : ℕ) (i : CubicSite) (d : C19Neighbor) :
    transfer u u K i d = 2 * Modes.accumulated u K i d := by
  have eq : PulseBalance.subtract 0 (-2) u u = u := by
    funext n j
    simp [PulseBalance.subtract]
  simpa only [eq,zero_mul,neg_mul,zero_sub,neg_neg] using PulseBalance.remove 0 (-2) u u K i d

theorem controlCost (u : Field) (K : ℕ) (i : CubicSite) (d : C19Neighbor) :
    Estimate (4 * Modes.accumulated u K i d) (evenCost K u i d) (oddCost K u i d) := by
  have h := (paired K u u i d).scale (1/2)
  rw [selfTransfer,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  convert h using 1 <;> ring

theorem planeCost (D : Patch) (t : ℤ) (u : Field) (K : ℕ) :
    Estimate (4 * Flyby.plane D t mass (Modes.accumulated u K))
      (Flyby.plane D t mass (evenCost K u)) (Flyby.plane D t mass (oddCost K u)) := by
  simp only [Flyby.plane,mass,one_mul,Finset.mul_sum]
  apply Estimate.total
  intro i _
  apply Estimate.total
  intro d _
  split
  · exact controlCost _ _ _ _
  · rw [mul_zero]; exact Estimate.empty

theorem energyBound (f : Flight) (N K : ℕ) (t : ℤ) :
    (4 * (PulseFlyby.energy f (N+K) t - PulseFlyby.energy f N t))^2 ≤
      budget f N K t evenCost * budget f N K t oddCost := by
  have e : PulseFlyby.energy f (N+K) t - PulseFlyby.energy f N t =
      Flyby.plane (screen f (N+K)) t mass (Modes.accumulated (shift (control f) N) K) := by
    rw [wideEnergy f _ _ (le_refl (N+K)),wideEnergy f N (N+K) (by omega)]
    simp only [Flyby.plane,← Finset.sum_sub_distrib,mass,one_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    split
    · exact splitEnergy _ _ _ _ _
    · ring
  rw [e]
  exact (planeCost _ _ _ _).product

def protectedAt (f : Flight) (N K : ℕ) : Prop :=
  ∀ t, PulseFlyby.onPath f t → budget f N K t evenCost * budget f N K t oddCost <
    (4 * PulseFlyby.energy f N t)^2

theorem preserve (f : Flight) (N K : ℕ) (p : PulseFlyby.measurable f N)
    (h : protectedAt f N K) : PulseFlyby.measurable f (N+K) := by
  intro t ht
  have b := lt_of_le_of_lt (energyBound f N K t) (h t ht)
  by_contra! e
  nlinarith only [b, mul_nonpos_of_nonpos_of_nonneg e (p t ht).le,
    sq_nonneg (PulseFlyby.energy f (N+K) t)]

/-- Only a *net positive* supply from the medium can erase the reading
once the front has reached the plane. No bound on that supply is assumed. -/
theorem lossRequiresSupply (f : Flight) (j : CubicSite) (h : f.run = Modes.setup j)
    (N : ℕ) (t : ℤ) (up : depth j + 2 < t) (reached : t ≤ depth j + 2*(N:ℤ))
    (loss : PulseFlyby.energy f N t ≤ 0) : 0 < Carrier.supplied f.run 0 N t := by
  have v := (Modes.strictlyForward j environment.self_of_nhds.1
    (n:=N) (by omega) (t:=t) (by omega) reached).1
  rw [← PulseFlyby.energyEq,h] at loss
  rw [h]
  change 0 < Carrier.volume (Modes.setup j) 0 N t at v
  have b : Carrier.volume (Modes.setup j) 0 N t =
      Carrier.net (Modes.setup j) 0 N t mass + Carrier.supplied (Modes.setup j) 0 N t :=
    Carrier.pairBalance _ _ _ _ _ _ up
  linarith only [b,v,loss]

/-- An exact retrace over the detector record leaves a readable
earlier turn unchanged. This is an implication, not a boundary condition. -/
theorem retraced (f : Flight) (N K : ℕ) (ok : PulseFlyby.measurable f N)
    (a : rev K (shift (control f) N) = shift (control f) N)
    (b : rev K (shift (response f) N) = shift (response f) N) :
    PulseFlyby.measurable f (N+K) ∧ PulseFlyby.turn f (N+K) = PulseFlyby.turn f N := by
  have zero (i d) : Modes.accumulated (shift (control f) N) K i d = 0 := by
    have z := reverseTransfer K (shift (control f) N) (shift (control f) N) i d
    rw [a,selfTransfer] at z
    linarith only [z]
  have q : PulseFlyby.measurable f (N+K) := by
    intro t ht
    have e := ok t ht
    rw [wideEnergy f N (N+K) (by omega)] at e
    rw [wideEnergy f (N+K) (N+K) le_rfl]
    have eq : Modes.accumulated (control f) (N+K) = Modes.accumulated (control f) N := by
      funext i d
      exact sub_eq_zero.mp ((splitEnergy _ _ _ _ _).trans (zero i d))
    rwa [eq]
  refine ⟨q,sub_eq_zero.mp ?_⟩
  rw [FlightAudit.twoCuts f N K ok q,← rows]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro d _
  have z := reverseTransfer K (shift (control f) N) (shift (response f) N) i d
  rw [a,b] at z
  have y : transfer (shift (control f) N) (shift (response f) N) K i d = 0 := by
    linarith only [z]
  rw [row,corrected,PulseBalance.remove,y,zero]
  ring

/-- Field tests for extending a readable record. The second bound
uses the actual new denominators, whose positivity follows from the first. -/
theorem extend (f : Flight) (N M : ℕ) (le : N ≤ M) (p : PulseFlyby.measurable f N)
    (safe : protectedAt f N (M-N)) (scale ε : ℝ) (he : 0 < ε)
    (small : scale^2 * (plus f N (M-N) * minus f N (M-N)) < (4*ε)^2) :
    PulseFlyby.measurable f M ∧
    |scale * (PulseFlyby.turn f M - PulseFlyby.turn f N)| < ε := by
  have q := preserve f _ _ p safe
  have h := turnBound f _ _ p q
  rw [Nat.add_sub_of_le le] at q h
  refine ⟨q,?_⟩
  have sq := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (sq_nonneg scale)) small
  have a : (scale * (PulseFlyby.turn f M - PulseFlyby.turn f N)) ^ 2 < ε^2 := by
    nlinarith only [sq]
  rw [← sq_lt_sq₀ (abs_nonneg _) he.le, sq_abs]
  exact a

open RefinedFlight (mesh cut cutMono)
open RadarMatch (Aligned clock)

/-- Same scale as in the reciprocal-clock proof. Use one previously
readable anchor time to propagate readability, separately from angular control. -/
def safeFrom (p : Aligned) (A : ℝ) : Prop :=
  (∀ᶠ n in atTop, PulseFlyby.measurable (p.record n) (cut n A)) ∧
    ∀ T, A ≤ T → ∀ᶠ n in atTop, protectedAt (p.record n) (cut n A) (cut n T - cut n A)

def smallMix (p : Aligned) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ T, B ≤ T → ∀ U, T ≤ U → ∀ᶠ n in atTop,
    let N := cut n T
    let K := cut n U - N
    ((latticeRadius (clock p.r) / mu) / mesh n)^2 *
      (plus (p.record n) N K * minus (p.record n) N K) < (4*ε)^2

theorem reads (p : Aligned) (A : ℝ) (h : safeFrom p A) (T : ℝ) (ht : A ≤ T) :
    ∀ᶠ n in atTop, PulseFlyby.measurable (p.record n) (cut n T) := by
  filter_upwards [h.1,h.2 T ht] with n a e
  have z := preserve _ _ _ a e
  rwa [Nat.add_sub_of_le (cutMono n ht)] at z

theorem late (p : Aligned) (A : ℝ) (h : safeFrom p A) (w : smallMix p) :
    FlightAudit.LateControl p.record cut mesh (latticeRadius (clock p.r)) := by
  intro ε he
  obtain ⟨B,hb⟩ := w ε he
  refine ⟨max 1 (max A B),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro T ht U hu
  have hA := (le_max_left A B).trans ((le_max_right _ _).trans ht)
  have hB := (le_max_right A B).trans ((le_max_right _ _).trans ht)
  filter_upwards [reads p A h T hA,reads p A h U (hA.trans hu),hb T hB U hu] with n a b g
  have m := cutMono n hu
  refine ⟨m,a,b,?_⟩
  have z := turnBound (p.record n) (cut n T) (cut n U - cut n T) a
    (by rwa [Nat.add_sub_of_le m])
  rw [Nat.add_sub_of_le m] at z
  have e := FlightAudit.twoCuts (p.record n) (cut n T) (cut n U-cut n T) a
    (by rwa [Nat.add_sub_of_le m])
  rw [Nat.add_sub_of_le m] at e
  rw [e] at z
  have sq := lt_of_le_of_lt (mul_le_mul_of_nonneg_left z
    (sq_nonneg ((latticeRadius (clock p.r)/mu)/mesh n))) g
  rw [← sq_lt_sq₀ (abs_nonneg _) he.le,sq_abs]
  simp only [div_eq_mul_inv] at sq ⊢
  nlinarith only [sq]

theorem settled (p : Aligned) (A : ℝ) (h : safeFrom p A) (w : smallMix p)
    {y : ℝ → ℝ} (fixed : ∀ᶠ T in atTop, Tendsto
      (FlightAudit.scaled p.record cut mesh (latticeRadius (clock p.r)) T) atTop (𝓝 (y T))) :
    ∃ L, Tendsto y atTop (𝓝 L) :=
  ((FlightAudit.sharp cutMono fixed).mp (late p A h w)).2

/-- Test the sufficient conditions on the very same flight. Even
restricted to the K+2 layers, full-field retracing is impossible. This
does not exclude cancellation on any particular detector. -/
theorem noRetrace (p : Aligned) (k N K : ℕ) (long : 0 < K) :
    ∃ i ∈ screen (p.record k) (N+K),
      shift (control (p.record k)) N 0 i = 0 ∧
      rev K (shift (control (p.record k)) N) 0 i ≠ 0 := by
  let j := RadarMatch.start (p.radius k) (p.travel k)
  have launch : (p.record k).run = Modes.setup j := (p.identical k).1
  let i := nose j (N+K)
  refine ⟨i,?_,?_,?_⟩
  · rw [screen,launch]
    exact reachMono _ (Nat.le_succ _) (reached j (N+K))
  · have far : PulseFront.tip j N < |lateral i - lateral j| + depth i := by
      have a := abs_nonneg (lateral i - lateral j)
      have e : depth i = depth j + 2*((N+K:ℕ):ℤ) := atDepth _ _
      unfold PulseFront.tip
      omega
    simp only [shift,control,launch,Nat.add_zero]
    exact (PulseFront.outside j i N 0 far N le_rfl).1
  · simp only [rev,shift,Nat.sub_zero,control,launch,← Nat.add_assoc]
    exact (RadarMatch.arrival j (N+K)).1.1

open RefinedFlight (mulN planeAt)

def afterFront (p : Aligned) :=
  ((p.L:ℝ) + (p.f.e.toNat:ℝ)) * Receiver.firstGap

/-- All four downstream half-spaces contain carrier energy at every late
cut. The time threshold is uniform in refinement. This is not a lower
bound on net crossing, because the local medium can supply energy. -/
theorem allFour (p : Aligned) (up : -2*(p.L:ℤ) < p.f.a)
    (k : ℕ) (hk : 0 < k) (T : ℝ) (ht : afterFront p ≤ T)
    (t : ℤ) (path : PulseFlyby.onPath (p.record k) t) :
    let f := p.record k
    let N := cut k T
    0 < Carrier.volume f.run 0 N t ∧
    Carrier.volume f.run 0 N t = PulseFlyby.energy f N t + Carrier.supplied f.run 0 N t := by
  let j := RadarMatch.start (p.radius k) (p.travel k)
  have launch : (p.record k).run = Modes.setup j := (p.identical k).1
  have dt : depth j = (mulN k:ℤ) * (-2*(p.L:ℤ)) := by
    rw [show j = _ from (p.position k).symm,RefinedFlight.dep,RadarMatch.startDepth]
  have bounds : planeAt k p.f.a ≤ t ∧ t ≤ planeAt k p.f.e := by
    change t = planeAt k p.f.a ∨ t = planeAt k p.f.c ∨ t = planeAt k p.f.d ∨ t = planeAt k p.f.e at path
    have a := RefinedFlight.planeOrder k p.f.incoming
    have b := RefinedFlight.planeOrder k (p.f.before.trans p.f.after)
    have c := RefinedFlight.planeOrder k p.f.outgoing
    omega
  have start : depth j + 2 < t := by
    have a := mul_le_mul_of_nonneg_left (show -2*(p.L:ℤ)+1 ≤ p.f.a by omega)
      (show 0 ≤ (mulN k:ℤ) by positivity)
    rw [mul_add,mul_one,← dt] at a
    have pos : 3*(k:ℤ)+2 < (mulN k:ℤ) := by unfold mulN; omega
    unfold planeAt at bounds
    omega
  have far : t ≤ depth j + 2 * (cut k T:ℤ) := by
    have n : (p.L + p.f.e.toNat) * mulN k ≤ cut k T := by
      unfold cut PulseSpeed.sample
      apply Nat.le_floor
      push_cast
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ Receiver.firstGapPos).mpr ht)
        (Nat.cast_nonneg _)
    have e : p.f.e.toNat ≥ 1 := by have := p.f.after.trans p.f.outgoing; omega
    have eq : (p.f.e.toNat : ℤ) = p.f.e := by omega
    have h : ((p.L:ℤ) + p.f.e) * (mulN k:ℤ) ≤ (cut k T:ℤ) := by
      rw [← eq]
      exact_mod_cast n
    have h0 : 0 ≤ p.f.e * (mulN k:ℤ) := mul_nonneg (by omega) (by positivity)
    have hb := bounds.2
    unfold planeAt at hb
    linarith only [h,h0,hb,dt,show 0 ≤ (k:ℤ) by positivity]
  dsimp only
  rw [← PulseFlyby.energyEq,launch]
  exact ⟨(Modes.strictlyForward j environment.self_of_nhds.1
    (n:=cut k T) (by omega) (t:=t) (by omega) far).1,Carrier.pairBalance _ _ _ _ _ _ start⟩

/- Total absolute *net* control transfer over detector links retained
by the old proof. Each link is summed over the whole window first. -/
open Classical in
def raw (f : Flight) (N K : ℕ) := agg f (N+K) fun i d =>
  if unused f N K i d then 0 else
  |Modes.accumulated (shift (control f) N) K i d|

theorem hiddenCost (f : Flight) (N K : ℕ) :
    (4 * raw f N K)^2 ≤ plus f N K * minus f N K := by
  apply Estimate.product
  simp only [raw,plus,minus,agg,Finset.mul_sum]
  apply Estimate.total
  intro i _
  apply Estimate.total
  intro d _
  split
  · rw [mul_zero]
    exact Estimate.empty
  · have a := controlCost (shift (control f) N) K i d
    have b := controlCost (corrected f N K i d) K i d
    refine ⟨add_nonneg a.left b.left,add_nonneg b.right a.right,?_⟩
    intro z hz
    have c := a.bound z hz
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at c
    rw [abs_mul,abs_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith only [c,mul_nonneg (sq_nonneg z) b.left,b.right]

/-- In particular the old test requires even unscaled control transfer
to tend to zero in every sufficiently late fixed window as the mesh shrinks. -/
theorem necessary (p : Aligned) (h : smallMix p) :
    ∃ B : ℝ, ∀ T, B ≤ T → ∀ U, T ≤ U →
      Tendsto (fun n => raw (p.record n) (cut n T) (cut n U - cut n T)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := h 1 one_pos
  refine ⟨B, fun T ht U hu => ?_⟩
  have c := div_pos p.profilePos mu_pos
  have lim : Tendsto (fun n => mesh n / (latticeRadius (clock p.r) / mu)) atTop (𝓝 0) := by
    simpa using (RefinedFlight.fine.mono_right nhdsWithin_le_nhds).div_const
      (latticeRadius (clock p.r) / mu)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards with n
    unfold raw agg
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro d _
    dsimp only
    split
    · exact le_rfl
    · exact abs_nonneg _
  · filter_upwards [hB T ht U hu] with n hn
    let x := raw (p.record n) (cut n T) (cut n U - cut n T)
    let y := (latticeRadius (clock p.r)/mu)/mesh n
    have hm := RefinedFlight.meshPos n
    have z : (y * (4*x))^2 < (4 * (1:ℝ))^2 := by
      rw [mul_pow]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (hiddenCost _ _ _) (sq_nonneg y)) hn
    have u : y * x ≤ 1 := by nlinarith only [z,sq_nonneg (y*x-1)]
    unfold y at u
    rw [div_mul_eq_mul_div,div_le_iff₀ hm,one_mul,mul_comm] at u
    exact (le_div_iff₀ c).mpr u

/-- Keep the control and centered-response factors on opposite sides
of each Cauchy estimate. Pure control and pure response products drop out. -/
def mixed (K : ℕ) (u v : Field) (i : CubicSite) (d : C19Neighbor) :=
  Real.sqrt (evenCost K u i d * oddCost K v i d) +
  Real.sqrt (oddCost K u i d * evenCost K v i d)

theorem mixedBound (K : ℕ) (u v : Field) (i : CubicSite) (d : C19Neighbor) :
    |4 * transfer u v K i d| ≤ mixed K u v i d ∧
    mixed K u v i d ^ 2 ≤ (evenCost K u i d + evenCost K v i d) *
      (oddCost K v i d + oddCost K u i d) := by
  have a := basic K (u+rev K u) (v-rev K v) i d
  have b := basic K (u-rev K u) (v+rev K v) i d
  constructor
  · rw [crossed]
    exact (abs_add_le _ _).trans (add_le_add
      (Real.abs_le_sqrt a.product) (Real.abs_le_sqrt b.product))
  · have p := controlCost u K i d
    have q := controlCost v K i d
    have eq (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
        (Real.sqrt (x*w) + Real.sqrt (y*z))^2 ≤ (x+z)*(w+y) := by
      have ha := Real.sq_sqrt (mul_nonneg hx hw)
      have hb := Real.sq_sqrt (mul_nonneg hy hz)
      have e : Real.sqrt (x*w) * Real.sqrt (y*z) =
          Real.sqrt (x*y) * Real.sqrt (z*w) := by
        rw [← Real.sqrt_mul (mul_nonneg hx hw),← Real.sqrt_mul (mul_nonneg hx hy)]
        congr 1
        ring
      nlinarith only [ha,hb,e,Real.sq_sqrt (mul_nonneg hx hy),Real.sq_sqrt (mul_nonneg hz hw),
        sq_nonneg (Real.sqrt (x*y) - Real.sqrt (z*w))]
    exact eq _ _ _ _ p.left p.right q.left q.right

/- A tighter test. The mixed cost of a zero corrected response is zero
regardless of the size of the travelling control. -/
open Classical in
def budgetMix (f : Flight) (N K : ℕ) := agg f (N+K) fun i d =>
  if unused f N K i d then 0 else
  mixed K (shift (control f) N) (corrected f N K i d) i d

theorem noCharge (K : ℕ) (u : Field) (i : CubicSite) (d : C19Neighbor) :
    mixed K u 0 i d = 0 := by
  have z : rev K 0 = 0 := by funext n i; rfl
  have v : OpticalReflection.energy 0 K i d = 0 := by
    simp [OpticalReflection.energy,OpticalReflection.size]
  simp [mixed,evenCost,oddCost,z,v]

theorem improved (f : Flight) (N K : ℕ) :
    budgetMix f N K ^ 2 ≤ plus f N K * minus f N K := by
  apply Estimate.product
  simp only [budgetMix,plus,minus,agg]
  apply Estimate.total
  intro i _
  apply Estimate.total
  intro d _
  split
  · exact Estimate.empty
  · let u := shift (control f) N
    let v := corrected f N K i d
    let a := evenCost K u i d + evenCost K v i d
    let b := oddCost K v i d + oddCost K u i d
    have h := paired K u v i d
    refine ⟨h.left,h.right,?_⟩
    intro z hz
    have p : |mixed K u v i d| ≤ Real.sqrt (a*b) :=
      Real.abs_le_sqrt (mixedBound K u v i d).2
    have e := mul_le_mul_of_nonneg_left p (show 0 ≤ 2*z by positivity)
    change _ ≤ z^2*a+b
    rw [Real.sqrt_mul h.left] at e
    apply e.trans
    nlinarith only [sq_nonneg (z * Real.sqrt a - Real.sqrt b),
      congrArg (fun w : ℝ => z^2*w) (Real.sq_sqrt h.left),Real.sq_sqrt h.right]

theorem tightTurn (f : Flight) (N K : ℕ) (h : PulseFlyby.measurable f N)
    (g : PulseFlyby.measurable f (N+K)) :
    |4 * (PulseFlyby.turn f (N+K) - PulseFlyby.turn f N)| ≤ budgetMix f N K := by
  rw [FlightAudit.twoCuts f N K h g,← rows]
  simp only [budgetMix,agg,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  split
  · next hu =>
    rw [row,corrected,PulseBalance.remove,hu.1,hu.2]
    simp
  · exact (mixedBound K _ _ _ _).1

/-- Physical conditions on the actual late fields. No input direction,
flight speed, or unweighted decay of the control is prescribed. -/
def remaining (p : Aligned) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ T, B ≤ T → ∀ U, T ≤ U → ∀ᶠ n in atTop,
    let N := cut n T
    let K := cut n U - N
    ((latticeRadius (clock p.r) / mu) / mesh n)^2 *
      budgetMix (p.record n) N K ^ 2 < (4*ε)^2

theorem relax (p : Aligned) (h : smallMix p) : remaining p := by
  intro ε he
  obtain ⟨B,hB⟩ := h ε he
  refine ⟨B,fun T ht U hu => ?_⟩
  filter_upwards [hB T ht U hu] with n hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (improved _ _ _) (sq_nonneg _)) hn

def exchangeMargin (p : Aligned) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ᶠ n in atTop, ∀ t, PulseFlyby.onPath (p.record n) t →
    Carrier.supplied (p.record n).run 0 (cut n T) t <
      Carrier.volume (p.record n).run 0 (cut n T) t

theorem sufficient (p : Aligned) (up : -2*(p.L:ℤ) < p.f.a)
    (s : exchangeMargin p) (w : remaining p) :
    FlightAudit.LateControl p.record cut mesh (latticeRadius (clock p.r)) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 s
  have read (T : ℝ) (ht : max A (afterFront p) ≤ T) :
      ∀ᶠ n in atTop, PulseFlyby.measurable (p.record n) (cut n T) := by
    filter_upwards [hA T ((le_max_left _ _).trans ht),eventually_gt_atTop (0:ℕ)] with n he hn
    intro t path
    have a := he t path
    rw [(allFour p up n hn T ((le_max_right _ _).trans ht) t path).2] at a
    linarith only [a]
  intro ε he
  obtain ⟨B,hb⟩ := w ε he
  refine ⟨max 1 (max (max A (afterFront p)) B),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro T ht U hu
  have enough := (le_max_left (max A (afterFront p)) B).trans ((le_max_right _ _).trans ht)
  have hB := (le_max_right (max A (afterFront p)) B).trans ((le_max_right _ _).trans ht)
  filter_upwards [read T enough,read U (enough.trans hu),hb T hB U hu] with n a b g
  have m := cutMono n hu
  refine ⟨m,a,b,?_⟩
  have z := tightTurn (p.record n) (cut n T) (cut n U - cut n T) a
    (by rwa [Nat.add_sub_of_le m])
  rw [Nat.add_sub_of_le m] at z
  have e := FlightAudit.twoCuts (p.record n) (cut n T) (cut n U-cut n T) a
    (by rwa [Nat.add_sub_of_le m])
  rw [Nat.add_sub_of_le m] at e
  rw [e] at z
  have z2 := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs] at z2
  have sq := lt_of_le_of_lt (mul_le_mul_of_nonneg_left z2
    (sq_nonneg ((latticeRadius (clock p.r)/mu)/mesh n))) g
  rw [← sq_lt_sq₀ (abs_nonneg _) he.le,sq_abs]
  simp only [div_eq_mul_inv] at sq ⊢
  nlinarith only [sq]

end LightDeflection.ReturnBound
