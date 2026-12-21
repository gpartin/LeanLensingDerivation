import LightDeflection.ReceiverDrive
noncomputable section
namespace LightDeflection.Receiver
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 1200000
open LightDeflection.EntranceTiming

def remainder (z : ℂ) (f : ℕ → ℂ) (m N : ℕ) := ‖track z f N - track z f m‖

def later (z : ℂ) (f : ℕ → ℂ) (m N : ℕ) :=
  remainder z f m N + remainder (star z) f m N

def wakeAt (q : History) (i : CubicSite) (m N : ℕ) :=
  later alpha (fun k => chiDrive (q (k+1)) i) m N +
  later beta (fun k => psiDrive (q (k+1)) i) m N

theorem interval (z : ℂ) (f : ℕ → ℂ) {m N : ℕ} (le : m ≤ N) :
    remainder z f m N = ‖∑ k ∈ Finset.Ico m N, (star z)^(k+1) * f k‖ := by
  rw [remainder,track,track,Finset.sum_Ico_eq_sub _ le]

theorem compareLater (z : ℂ) (f : ℕ → ℂ) (m N : ℕ) :
    pair z f N ≤ later z f m N + pair z f m ∧
    later z f m N ≤ pair z f N + pair z f m := by
  have p (v : ℂ) := norm_sub_le (track v f N) (track v f m)
  have g (v : ℂ) := norm_sub_norm_le (track v f N) (track v f m)
  unfold pair later remainder
  constructor <;> linarith only [g z,g (star z),p z,p (star z)]

theorem endpoint {z : ℂ} {x f : ℕ → ℂ} (u : unit z) (hi : 0.36 < z.im)
    (h : driven z x f) (N : ℕ) :
    0.4 * ‖x (N+1)‖ ≤ pair z f N := by
  have d : ‖z‖ = 1 := by
    have e := norm_unit u
    rw [Complex.normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg z]
  have r := norm_sub_norm_le (x (N+1)) (star z*x N)
  rw [← (channelNorm u h N).1,norm_mul,norm_star,d] at r
  have p := (comparison u hi h N).1
  unfold pair at *
  linarith only [p,r,norm_nonneg (track z f N),norm_nonneg (track (star z) f N)]

theorem residualBounds {q : History} (freeQ : Stage1.FreelyEvolves Wave.tick q)
    {i : CubicSite} (z : axial (q 0) i) (o : axial (q 1) i) (m N : ℕ) :
    0.4*size (q (N+1)) i ≤ wakeAt q i m N + scoreAt q i m ∧
    wakeAt q i m N ≤ 2*(size (q N) i + size (q (N+1)) i) + scoreAt q i m := by
  obtain ⟨r,t⟩ := drives freeQ z o
  have a := endpoint reference_rotors.1 alphaBounds.2.2.1 r N
  have b := endpoint reference_rotors.2.1 (by linarith [betaBounds.2]) t N
  have p := compareLater alpha (fun k => chiDrive (q (k+1)) i) m N
  have u := compareLater beta (fun k => psiDrive (q (k+1)) i) m N
  have e := (signalBounds freeQ z o N).2
  simp only [size,scoreAt,wakeAt] at e ⊢
  constructor
  · linarith only [p.1,u.1,a,b]
  · linarith only [p.2,u.2,e]

end LightDeflection.Receiver
