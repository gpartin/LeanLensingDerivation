import LightDeflection.LaunchEdge
import MaxwellPackets.Balance

/- Independent consumer check against LeanMaxwellDerivation 880d86a2.
Run check_packet_balance.py with the two sibling libraries built. -/
noncomputable section
namespace LightDeflection.PacketBalance
open LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Joint
open MaxwellPackets
set_option maxHeartbeats 1400000

/-- The same signed measurements on the two real quadratures of χ[0].
MaxwellPackets scales by tick². Undo that scaling exactly. -/
abbrev re (q : History) := Balance.part q 0 Complex.reCLM
abbrev im (q : History) := Balance.part q 0 Complex.imCLM

def flow (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  361*(Balance.flux (re q) n i d + Balance.flux (im q) n i d)

def energy (q : History) (n : ℕ) (i : CubicSite) :=
  361*(Balance.energy (re q) n i + Balance.energy (im q) n i)

def jump (q : History) (n : ℕ) (i : CubicSite) :=
  Complex.normSq (Carrier.amp q (n+1) i - Carrier.amp q n i)

def stored (q : History) (n : ℕ) : Flyby.Bond := fun i d =>
  c19Weight d * (jump q n (nb i d) - jump q n i) / 4

theorem realWork {q : History} (h : Stage1.FreelyEvolves Wave.tick q) (n : ℕ) (i : CubicSite) :
    Balance.energy (re q) (n+1) i - Balance.energy (re q) n i =
      ∑ d, Balance.flux (re q) n i d - Wave.tick^2/2 *
        Wave.Live.load (q (n+1)) i 0 * Balance.spanTime (re q) n i :=
  Balance.work (Balance.coupled h 0) n i

theorem localFlow (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    Carrier.flow q n i d = flow q n i d + (stored q (n+1) i d - stored q n i d) := by
  simp [Carrier.flow,Carrier.flux,flow,stored,jump,re,im,Balance.flux,Balance.part,
    Balance.spanTime,Balance.diff,Balance.next,Wave.tick,ApprovedLight.step,
    Carrier.amp,nb,dotR,Complex.normSq_apply,Complex.mul_re]
  ring

theorem localEnergy (q : History) (n : ℕ) (i : CubicSite) :
    Carrier.energy q n i = energy q n i + ∑ d, stored q n i d := by
  have k : (337/2:ℝ) * jump q n i =
      361*( (re q (n+1) i - re q n i)^2 / 2 + (im q (n+1) i - im q n i)^2 / 2 ) -
      ∑ d : C19Neighbor, c19Weight d * jump q n i / 2 := by
    rw [← Finset.sum_div,← Finset.sum_mul,Carrier.total]
    simp [jump,re,im,Balance.part,Carrier.amp,Complex.normSq_apply]
    ring
  unfold Carrier.energy energy Balance.energy
  rw [show 337/2*Complex.normSq (Carrier.amp q (n+1) i - Carrier.amp q n i) = _ from k,
    sub_add_eq_add_sub,add_sub_assoc]
  conv_rhs => arg 1; rw [add_add_add_comm,mul_add]
  conv_rhs => rw [add_assoc]
  congr 1
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp [Carrier.linkEnergy,stored,jump,Carrier.amp,re,im,Balance.part,Balance.diff,
    Balance.next,nb,Wave.tick,ApprovedLight.step,Complex.normSq_apply]
  ring

theorem across (r : Run) (s : ℝ) (N : ℕ) (i : CubicSite) (d : C19Neighbor) :
    Carrier.across r s N i d = (∑ n ∈ Finset.range N, flow (lit r s) n i d) +
      (stored (lit r s) N i d - stored (lit r s) 0 i d) := by
  unfold Carrier.across
  simp only [localFlow,Finset.sum_add_distrib]
  rw [Finset.sum_range_sub (fun n => stored (lit r s) n i d)]

def net (r : Run) (s : ℝ) (N : ℕ) (t : ℤ) (w : Flyby.Bond) :=
  Flyby.plane (reach r.A (N+1)) t w (fun i d => ∑ n ∈ Finset.range N, flow (lit r s) n i d)

def edge (r : Run) (s : ℝ) (N : ℕ) (t : ℤ) (w : Flyby.Bond) :=
  Flyby.plane (reach r.A (N+1)) t w (fun i d =>
    stored (lit r s) N i d - stored (lit r s) 0 i d)

theorem receiver (r : Run) (s : ℝ) (N : ℕ) (t : ℤ) (w : Flyby.Bond) :
    Carrier.net r s N t w = net r s N t w + edge r s N t w := by
  unfold Carrier.net net edge Flyby.plane
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  split
  · rw [across,mul_add]
  · ring

/-- A stopped transverse component on the control at a single endpoint.
No requirement on its source derivative or on the phase of other fields. -/
def still (r : Run) (n : ℕ) (i : CubicSite) :=
  Carrier.amp (lit r 0) (n+1) i = Carrier.amp (lit r 0) n i

theorem quietJump {r : Run} {n : ℕ} {i : CubicSite} (h : still r n i) :
    jump (lit r 0) n i = 0 ∧ HasDerivAt (fun s => jump (lit r s) n i) 0 0 := by
  have d := Modes.squaredResponse ((OpticalReflection.response r (n+1) i).fun_sub
    (OpticalReflection.response r n i))
  unfold still at h
  unfold OpticalReflection.wave at d
  rw [h,sub_self,show ∀ z, dotR 0 z = 0 from fun z => by simp [dotR],mul_zero] at d
  exact ⟨by simp [jump,h],d⟩

theorem fixedStart (r : Run) (i : CubicSite) :
    HasDerivAt (fun s => jump (lit r s) 0 i) 0 0 := by
  have e : (fun s => jump (lit r s) 0 i) = fun _ : ℝ => jump (lit r 0) 0 i := by
    funext s
    simp only [jump,zero_add,(sameSeed r s i).1,(sameSeed r s i).2]
  rw [e]
  exact hasDerivAt_const _ _

def clear (r : Run) (N : ℕ) (t : ℤ) (k : ℕ) :=
  ∀ i ∈ reach r.A (N+1), ∀ d : C19Neighbor, t ≤ depth i ∧ depth (nb i d) < t →
    still r k i ∧ still r k (nb i d)

variable {r : Run} {N : ℕ} {t : ℤ}

theorem edgeSlope (last : clear r N t N) (w : Flyby.Bond) :
    HasDerivAt (fun s => edge r s N t w) 0 0 := by
  have term (i) (hi : i ∈ reach r.A (N+1)) (d : C19Neighbor) :
      HasDerivAt (fun s => if t ≤ depth i ∧ depth (nb i d) < t then w i d *
        (stored (lit r s) N i d - stored (lit r s) 0 i d) else 0) 0 0 := by
    by_cases c : t ≤ depth i ∧ depth (nb i d) < t
    · obtain ⟨p,q⟩ := last i hi d c
      have f := ((((quietJump q).2.fun_sub (quietJump p).2).const_mul (c19Weight d)).div_const 4)
      have g := ((((fixedStart r (nb i d)).fun_sub (fixedStart r i)).const_mul (c19Weight d)).div_const 4)
      simpa only [c,ite_true,sub_self,mul_zero,zero_div,stored] using! (f.fun_sub g).const_mul (w i d)
    · simp only [c,ite_false]
      exact hasDerivAt_const _ _
  have k := HasDerivAt.fun_sum (u:=reach r.A (N+1)) fun i h =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun d _ => term i h d
  simpa only [edge,Flyby.plane,Finset.sum_const_zero] using! k

theorem edgeZero (first : clear r N t 0) (last : clear r N t N) (w : Flyby.Bond) :
    edge r 0 N t w = 0 := by
  unfold edge Flyby.plane
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro d _
  split
  next c =>
    obtain ⟨a,b⟩ := first i hi d c
    obtain ⟨u,v⟩ := last i hi d c
    simp [stored,(quietJump a).1,(quietJump b).1,(quietJump u).1,(quietJump v).1]
  · rfl

theorem weakNet (last : clear r N t N) (w : Flyby.Bond) :
    deriv (fun s => net r s N t w) 0 = deriv (fun s => Carrier.net r s N t w) 0 := by
  have eq : (fun s => net r s N t w) = fun s => Carrier.net r s N t w - edge r s N t w := by
    funext s
    rw [receiver,add_sub_cancel_right]
  have k := ((Carrier.smoothNet r N t w).hasDerivAt.fun_sub (edgeSlope last w)).deriv
  rw [eq,k,sub_zero]

/-- No need to assume a vanishing first variation at the final layer.
The control alone must be temporally stationary on the crossing links. -/
theorem reading (x : Shot) (first : clear x.j x.N t 0) (last : clear x.j x.N t x.N) :
    Passage.reading x.j x.b t x.N =
      deriv (fun s => net x.j s x.N t (offset x.b)) 0 / net x.j 0 x.N t mass := by
  have e : net x.j 0 x.N t mass = Carrier.net x.j 0 x.N t mass := by
    rw [receiver,edgeZero first last,add_zero]
  rw [← Passage.exactReading x 0 t,Joint.planeRate,e,weakNet last]
  have u : (fun s => Flyby.plane (reach x.j.A (x.N+1)) t (offset x.b) (linkRecord 0 (lit x.j s) x.N)) =
      (fun s => Carrier.net x.j s x.N t (offset x.b)) := funext fun s => (Joint.planeEq 0 _ _ _ _ _).symm
  rw [u]

theorem totalEnergy (r : Run) (s : ℝ) (n : ℕ) :
    (∑ i ∈ reach r.A (n+1), Carrier.energy (lit r s) n i) =
      ∑ i ∈ reach r.A (n+1), energy (lit r s) n i := by
  have off (i : CubicSite) (hi : i ∉ reach r.A n) : jump (lit r s) n i = 0 := by
    obtain ⟨p,q⟩ := Carrier.silent r s hi n le_rfl
    simp [jump,p,q]
  simp only [localEnergy,Finset.sum_add_distrib]
  rw [add_eq_left,Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  rw [show (∑ i ∈ reach r.A (n+1), stored (lit r s) n i d) =
      c19Weight d * (∑ i ∈ reach r.A (n+1),
        (jump (lit r s) n (nb i d) - jump (lit r s) n i))/4 by
      simp only [stored,Finset.mul_sum,Finset.sum_div]]
  rw [Finset.sum_sub_distrib,Modes.fullShift _ _ (reach r.A (n+1)) off (Finset.Subset.refl _) d,sub_self,
    mul_zero,zero_div]

/-- The weak angle is a signed difference. Separate gross tallies cannot
be substituted into this identity. -/
def turn {x : Shot} (u : Span x) :=
  let m := fun t => deriv (fun s => net x.j s x.N t (offset x.b)) 0 / net x.j 0 x.N t mass
  (m u.hi - m u.lo) / Flyby.separation u.lo u.hi

def complete {x : Shot} (u : Span x) :=
  ∀ z, z = u.lo ∨ z = u.hi → clear x.j x.N z 0 ∧ clear x.j x.N z x.N

theorem direction {x : Shot} (u : Span x) (h : complete u) : Passage.spanTurn u = turn u := by
  obtain ⟨a,b⟩ := h _ (.inl rfl)
  obtain ⟨c,d⟩ := h _ (.inr rfl)
  rw [Passage.spanTurn,reading x a b,reading x c d]
  rfl

theorem angle (p : Sample) (a : complete p.incoming) (b : complete p.outgoing) :
    Passage.beam p = (p.x.b:ℝ) * (turn p.incoming - turn p.outgoing) := by
  rw [Passage.beam,direction _ a,direction _ b]

#print axioms LightDeflection.PacketBalance.realWork
#print axioms LightDeflection.PacketBalance.localFlow
#print axioms LightDeflection.PacketBalance.localEnergy
#print axioms LightDeflection.PacketBalance.across
#print axioms LightDeflection.PacketBalance.receiver
#print axioms LightDeflection.PacketBalance.quietJump
#print axioms LightDeflection.PacketBalance.fixedStart
#print axioms LightDeflection.PacketBalance.edgeSlope
#print axioms LightDeflection.PacketBalance.edgeZero
#print axioms LightDeflection.PacketBalance.weakNet
#print axioms LightDeflection.PacketBalance.reading
#print axioms LightDeflection.PacketBalance.totalEnergy
#print axioms LightDeflection.PacketBalance.direction
#print axioms LightDeflection.PacketBalance.angle

end LightDeflection.PacketBalance
