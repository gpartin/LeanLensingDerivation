import LightDeflection.PairPassage
import LightDeflection.BrightPlane
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Four fixed laboratory time multipliers with unrestricted spatial envelopes. -/
def fourTones (f : Field) :=
  ∃ (a b c d : ℂ) (u v w x : CubicSite → ℂ),
    f = tone a u + tone b v + tone c w + tone d x

def notch (z : ℂ) (f : Field) : Field := fun n i => f (n+1) i - z*f n i

theorem notchSum (z : ℂ) (f g : Field) : notch z (f+g) = notch z f + notch z g := by
  funext n i
  simp only [notch,Pi.add_apply]
  ring

theorem notchTone (z w : ℂ) (u : CubicSite → ℂ) :
    notch z (tone w u) = tone w (fun i => (w-z)*u i) := by
  funext n i
  simp only [notch,tone,pow_succ]
  ring

theorem silentFour {f : Field} (h : fourTones f) (i : CubicSite)
    (quiet : ∀ n : ℕ, n ≤ 3 → f n i = 0) : f 4 i = 0 := by
  obtain ⟨a,b,c,d,u,v,w,x,e⟩ := h
  have k : notch a (notch b (notch c (notch d f))) 0 i = 0 := by
    rw [e]
    simp only [notchSum,notchTone,Pi.add_apply,tone,sub_self,zero_mul,mul_zero,add_zero]
  simpa [notch,quiet 0 (by decide),quiet 1 (by decide),quiet 2 (by decide),
    quiet 3 (by decide)] using k

def matterField (j : CubicSite) (s : ℝ) : Field := fun n i => (lit (setup j) s n).psi i 0

/-- Three forward stencil hops reach depth +6 relative to the launch.
Each channel is silent at this site at times 0 through 3. At least one
becomes live at time 4. Even different four-frequency lists cannot
represent both time histories from launch. -/
theorem pulseNeedsMore (j : CubicSite) :
    ∀ᶠ s : ℝ in 𝓝 0, ¬ (fourTones (launchField j s) ∧ fourTones (matterField j s)) := by
  filter_upwards [environment] with s hb
  let i := nose j 3
  have depthI : depth i = depth j + 2*(3:ℤ) := atDepth j 3
  have seed : (back^[3]) i ∈ tandem j := by
    rw [findSeed]
    exact (tandemTip j).1
  have live := (spot exampleLaunch (Real.pi/3) (tandem j) (depth j) hb.1 3 i depthI seed).1
  have z (n : ℕ) (hn : n ≤ 3) : launchField j s n i = 0 ∧ matterField j s n i = 0 := by
    cases n with
    | zero =>
      have hh : ¬ depth i ≤ depth j := by omega
      have eh : (lit (setup j) s 0).chi i = (Stage2.history s 0).chi i := by
        simp [lit,setup,pair,packet,cross,evolve,join,hh]
      have ep : (lit (setup j) s 0).psi i = (Stage2.history s 0).psi i := by
        simp [lit,setup,pair,packet,cross,evolve,join,hh]
      unfold launchField Carrier.amp matterField
      rw [eh,ep]
      exact ⟨(gravityAxial s 0 i).1,(gravityAxial s 0 i).2.2.1⟩
    | succ n =>
      have e := packetCone exampleLaunch (Real.pi/3) (tandem j) (depth j) hb.1 n i (by omega)
      exact ⟨e.1,e.2.2.1⟩
  rintro ⟨p,q⟩
  exact live.signal.elim (fun h => h (silentFour p i (fun n hn => (z n hn).1)))
    (fun h => h (silentFour q i (fun n hn => (z n hn).2)))

end LightDeflection.Dynamic.Flyby.Modes
