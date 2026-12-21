import LightDeflection.OccupiedLaunch
import LightDeflection.ModalDrive
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def setup (j : CubicSite) := pair exampleLaunch (Real.pi/3) j

def weight (i : CubicSite) : ℂ :=
  circle (phase - LeanDirac.latticePhase (Wave.scale (Real.pi/3) ray) i)

def trace (j : CubicSite) (s : ℝ) : Trace where
  u n := alpha * star alpha^n * ∑ i ∈ reach (tandem j) (n-1),
    weight i * (lit (setup j) s n).chi i 0
  v n := beta * star beta^n * ∑ i ∈ reach (tandem j) (n-1),
    weight i * (lit (setup j) s n).psi i 0

/-- At this spatial frequency both members of the actual finite launch add
in phase. The same two-layer data apply at every gravitational strength. -/
theorem start (j : CubicSite) (s : ℝ) :
    (trace j s).u 0 = alpha * (circle phase * 2) ∧ (trace j s).v 0 = 0 ∧
    (trace j s).u 1 = 2 ∧ (trace j s).v 1 = 0 := by
  have up (i) (hi : i ∈ tandem j) : depth i ≤ depth j := by
    rcases Finset.mem_insert.mp hi with e|e
    · exact le_of_eq (congrArg depth e)
    rw [Finset.mem_singleton.mp e,retreat]
    omega
  have amp (n : ℕ) (i) (hi : i ∈ tandem j) (hn : n = 0 ∨ n = 1) :
      (lit (setup j) s n).chi i 0 =
        circle (LeanDirac.latticePhase (Wave.scale (Real.pi/3) ray) i - (n:ℝ)*phase) ∧
      (lit (setup j) s n).psi i 0 = 0 := by
    rcases hn with rfl|rfl <;>
      simp [lit,setup,pair,packet,cross,join,evolve,source,prepared,up i hi,hi,beam,
        Wave.history,Wave.carrier,Wave.profile,Wave.tangent,mode,exampleLaunch,circle,phase,ray]
  have mul (x y : ℝ) : circle x * circle y = circle (x+y) := by
    apply Complex.ext <;> simp [circle,Real.cos_add,Real.sin_add]
    ring
  have c (i) (hi : i ∈ tandem j) :
      weight i * (lit (setup j) s 0).chi i 0 = circle phase := by
    rw [(amp 0 i hi (Or.inl rfl)).1,weight,mul]
    congr 1
    push_cast
    ring
  have d (i) (hi : i ∈ tandem j) :
      weight i * (lit (setup j) s 1).chi i 0 = 1 := by
    rw [(amp 1 i hi (Or.inr rfl)).1,weight,mul]
    apply Complex.ext <;> simp [circle]
  have card : (tandem j).card = 2 := by
    have h : j ≠ back j := by
      intro h
      have e := congrArg depth h
      rw [retreat] at e
      omega
    simp [tandem,h]
  have v (n : ℕ) (hn : n=0 ∨ n=1) :
      (∑ i ∈ tandem j, weight i * (lit (setup j) s n).psi i 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [(amp n i hi hn).2,mul_zero]
  have u : alpha*star alpha=1 := (mul_comm _ _).trans reference_rotors.1
  simp only [trace,Nat.reduceSub,reach,pow_zero,pow_one,mul_one,
    Finset.sum_congr rfl c,Finset.sum_congr rfl d,Finset.sum_const,card,
    nsmul_eq_mul,Nat.cast_ofNat,v 0 (Or.inl rfl),v 1 (Or.inr rfl),mul_zero,u,one_mul]
  simp [mul_comm]

theorem launchedScore {x : ℝ} (h : seen 22 x) :
    ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧ ∀ j s,
      signal x U V (trace j s) 0 ≠ 0 ∧
      ∀ N, demod x U V (trace j s) N = signal x U V (trace j s) 0 +
        ∑ n ∈ Finset.range N, drive 22 x U V (trace j s) n := by
  obtain ⟨U,V,hU,hV,law,bright⟩ := forcedScore h
  refine ⟨U,V,hU,hV,fun j s => ⟨?_,law _⟩⟩
  obtain ⟨a,b,c,d⟩ := start j s
  unfold signal
  rw [a,b,c,d]
  exact bright _ _ launchBand.le (by norm_num)

end LightDeflection.Dynamic.Flyby.Modes
