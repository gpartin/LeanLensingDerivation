import LightDeflection.EmptySeed
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Matter

theorem probeFree (a : Launch) (e : ℝ) (p : ℝ → CubicSite → ℝ) (s : ℝ) :
    Stage1.FreelyEvolves Wave.tick (probe a e p s) := free _ _ _

theorem seedZero (a : Launch) (e : ℝ) (n : ℕ) (p : CubicSite → ℝ) (h : ∀ i, p i = 0) :
    waveSeed a e 0 n p = beam a e n := by
  have hp : p = fun _ => 0 := funext h
  subst p
  simp [waveSeed,rotatingLayers,V2.clockAmplitude,beam,Wave.history]
  funext i k
  simp [c3ScaleComplex,c3Zero]

theorem controlWave (a : Launch) (e : ℝ) (p : ℝ → CubicSite → ℝ) (h : ∀ i, p 0 i = 0) :
    probe a e p 0 = beam a e := by
  have t : Stage1.FreelyEvolves Wave.tick (beam a e) := Wave.native_wave (mode a) e
  funext n
  induction n using Nat.twoStepInduction with
  | zero => exact seedZero a e 0 _ h
  | one => exact seedZero a e 1 _ h
  | more n u v => rw [forced (probeFree a e p 0) n,forced t n,u,v]

theorem tailRegular (a : Launch) (e : ℝ) (n : ℕ) :
    regular (fun s => probe a e tailP s n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact seedRegular a e 0
  | one => exact seedRegular a e 1
  | more n x y =>
    exact nextSmooth (x:=fun s => probe a e tailP s n) (y:=fun s => probe a e tailP s (n+1)) x y

theorem seedAgreement (a : Launch) (e s : ℝ) (n : ℕ) (i : CubicSite) (hi : i ≠ 0) :
    same (waveSeed a e s n (P s)) (waveSeed a e s n (tailP s)) i := by
  have h : P s i = tailP s i := by simp [P,source,hi,tailP]
  exact ⟨by simp only [waveSeed,rotatingLayers,h],rfl⟩

theorem coneAgreement (a : Launch) (e s : ℝ) (A : Patch) (n : ℕ) (i : CubicSite)
    (h : safe A n i) :
    same (probe a e P s n) (probe a e tailP s n) i ∧
    same (probe a e P s (n+1)) (probe a e tailP s (n+1)) i := by
  induction n generalizing i with
  | zero => exact ⟨seedAgreement a e s 0 i h.2,seedAgreement a e s 1 i h.2⟩
  | succ n ih =>
    obtain ⟨x,y⟩ := ih i h.1
    exact ⟨y,locality Wave.tick x y (fun d => (ih _ (h.2 d)).2)⟩

end LightDeflection.EmptyFar
