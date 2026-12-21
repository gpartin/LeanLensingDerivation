import LightDeflection.PushRotate
import LightDeflection.PushTrace
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

variable {i j : CubicSite}

theorem unitLocal (hi : i ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, star (tuned i s) * tuned i s = 1 := by
  have c : ContinuousAt (fun s => 1-turn i s ^2) 0 :=
    ((turnSlope i hi).pow 2).const_sub 1 |>.continuousAt
  have pos : 0 < 1-turn i 0 ^2 := by rw [turnZero,sinLaw]; linarith [rangeU.1]
  filter_upwards [c.eventually (lt_mem_nhds pos)] with s hs
  have t : pitch i s ^2 = 1 - turn i s ^2 := Real.sq_sqrt (le_of_lt hs)
  apply Complex.ext <;> simp [tuned,Complex.mul_re,Complex.mul_im]
  · nlinarith
  · ring

/-- Pick the local matter phase of another endpoint as a phase reference. -/
def rephase (f : CubicSite → CubicSite) (s : ℝ) (k : CubicSite) :=
  tuned (f k) s * star (tuned k s)

theorem sameFree (f : CubicSite → CubicSite) :
    rephase f 0 = fun _ => 1 := by
  funext k
  rw [rephase,mul_comm]
  exact beatZero k (f k)

theorem isRotation (f : CubicSite → CubicSite) (hi : i ≠ 0) (hf : f i ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, star (rephase f s i) * rephase f s i = 1 := by
  filter_upwards [unitLocal hi,unitLocal hf] with s p q
  rw [rephase,star_mul,star_star]
  linear_combination (star (tuned (f i) s)*tuned (f i) s)*p + q

theorem rotatedPair (A : Patch) (f : CubicSite → CubicSite) (a : ℝ)
    (hi : i ≠ 0) (m : i ∈ A) :
    ∀ᶠ s : ℝ in 𝓝 0, W (spinTrial A a s (rephase f s) 2) i =
      ![0,↑(strength a i s)*tuned (f i) s*Complex.I,0] := by
  filter_upwards [environment,onPair A (fun _ => 0) a i m hi,unitLocal hi] with s h p q
  funext k
  rw [rotatedW _ _ _ h.1,p]
  fin_cases k <;> simp [rephase]
  simp only [Complex.star_def] at q
  linear_combination (tuned (f i) s * ↑(strength a i s) * Complex.I)*q

def controlled (i j : CubicSite) (u : Shape) (a : ℝ)
    (f : CubicSite → CubicSite) (s : ℝ) :=
  accel (center u {i,j} (spinTrial {i,j} a s (rephase f s)) (history s)) 0

theorem phaseLaw (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    {u : Shape} (hu : u j-u i = 1) (a : ℝ) (f : CubicSite → CubicSite) :
    ∀ᶠ s : ℝ in 𝓝 0, controlled i j u a f s =
      2 * (strength a i s * strength a j s / 361 *
      (-(beat (f i) (f j) s).im)) / (dose i s + dose j s) := by
  filter_upwards [environment,rotatedPair {i,j} f a hi (by simp),
    rotatedPair {i,j} f a hj (by simp),chargePair e (fun _ => 0) a] with s h l r d
  let q := spinTrial {i,j} a s (rephase f s)
  have b := sameStart {i,j} a (rephase f s) h.1
  have off : ∀ k, k ∉ ({i,j} : Patch) → W (q 2) k = 0 := by
    intro k hk
    funext t
    unfold q
    rw [rotatedW _ _ _ h.1,noOuter {i,j} _ a h.1 k hk]
    simp
  have c : amount {i,j} q (history s) = (dose i s + dose j s)/(1/19) := by
    rw [← d,amount,amount,moment,moment]
    exact Finset.sum_congr rfl fun k _ => by rw [show excess q _ 0 k = _ from (b.2 k).1]
  have v : flow (q 2) i j = strength a i s * strength a j s / 361 *
      (-(beat (f i) (f j) s).im) := by
    unfold q
    rw [flowArea,l,r]
    simp [beat,Fin.sum_univ_succ,Complex.mul_im,Complex.mul_re]
    ring
  obtain ⟨z,y⟩ := shortCenter b.1 e rfl off u
  rw [c,v,hu] at y
  rw [controlled,accel,show ∀ a b c : ℝ, a-2*b+c=(a-b)-(b-c) by intros; ring,
    y,z,sub_self,sub_zero,H]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring


/-- The same unforced preparation at zero source admits both suppression
and reversal when the initial transverse phases track the source. -/
theorem controlTest (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    {u : Shape} (hu : u j-u i = 1) (a : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0,
      controlled i j u a (fun _ => i) s = 0 ∧
      controlled i j u a (Equiv.swap i j) s = -acceleration i j u a 0 s := by
  filter_upwards [phaseLaw e hi hj hu a (fun _ => i),
    phaseLaw e hi hj hu a (Equiv.swap i j),dynamics e hi hj hu a 0, unitLocal hi]
    with s c d b w
  have rev : (beat j i s).im = -(beat i j s).im := by
    simp [beat,Complex.mul_im]
    ring
  constructor
  · rw [c,beat,w]
    simp
  · rw [d,Equiv.swap_apply_left,Equiv.swap_apply_right,rev,b.2.2,linkAccel,linkFlow]
    ring


theorem identicalFreeTrial (A : Patch) (a : ℝ) (f : CubicSite → CubicSite) :
    spinTrial A a 0 (rephase f 0) = launchPair A (fun _ => 0) a 0 := by
  rw [sameFree,spinTrial,launchPair]
  have z : spinPrior A a 0 (fun _ => 1) = priorPair A (fun _ => 0) a 0 := by
    simp only [spinPrior,priorPair,mul_one]
    congr 1
    funext k
    by_cases h : k ∈ A <;> simp [h]
  rw [z]

theorem releaseSigns {j : CubicSite} (h : 0 < lateral j) {a : ℝ} (ha : a ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < acceleration (outward j) j inwardChart a 0 s ∧
      controlled (outward j) j inwardChart a (fun _ => outward j) s = 0 ∧
      controlled (outward j) j inwardChart a (Equiv.swap (outward j) j) s < 0 := by
  obtain ⟨hi,hj,_⟩ := nearer h
  obtain ⟨e,u⟩ := radialLink j
  filter_upwards [inwardRelease h ha,(controlTest e hi hj u a).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with s y c
  exact ⟨y,c.1,c.2.trans_lt (neg_lt_zero.mpr y)⟩

end LightDeflection.Matter
