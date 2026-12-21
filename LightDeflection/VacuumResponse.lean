import LightDeflection.ForceTangent
import LightDeflection.BodyCore

noncomputable section
namespace LightDeflection.Shortcuts
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Matter

open LightDeflection.Dynamic.Flyby

/-- The first variation of the on-site term vanishes at the vacuum
radius, even if the nearby family changes that radius. -/
theorem flatVacuum (x : ℝ → Q) (i : CubicSite)
    (p : ∀ s, (x s).psi i = c3Zero)
    (c : density ((x 0).chi i) = 361)
    (d : DifferentiableAt ℝ (fun s => density ((x s).chi i)) 0)
    (a : HasDerivAt (fun s => (x s).chi i 0) 0 0) :
    HasDerivAt (fun s => Carrier.forcing (x s) i) 0 0 := by
  have w := ((((d.hasDerivAt.sub_const 361).pow 5).const_mul 3).div_const (19^8)).neg
  have v := w.ofReal_comp.fun_mul a
  have zero : density c3Zero = 0 := by simp [density,c3Zero]
  simp only [Carrier.forcing,onC,p,zero]
  simpa [c,adj,c3Zero,Pi.pow_apply,Function.comp_def] using! v

theorem quietBonds (f : ℝ → CubicSite → ℂ)
    (a : ∀ i, HasDerivAt (fun s => f s i) 0 0) (i : CubicSite) :
    HasDerivAt (fun s => bonds i (f s)) 0 0 := by
  have b (d : C19Neighbor) : HasDerivAt
      (fun s => (c19Weight d:ℂ)*(f s (nb i d)-f s i)) 0 0 := by
    simpa using! (((a (nb i d)).sub (a i)).const_mul (c19Weight d:ℂ))
  unfold bonds
  simpa using! HasDerivAt.fun_sum (u := Finset.univ) (fun d _ => b d)

/-- Every fixed layer of the transverse component. A radius
perturbation may be present, but the launch in component 0 is held
fixed to first order. This is not a uniform late-time estimate. -/
theorem quietTransverse (q : ℝ → ℕ → Q)
    (free : ∀ s, Stage1.FreelyEvolves (1/19) (q s))
    (p : ∀ s n i, (q s n).psi i = c3Zero)
    (c : ∀ n i, density ((q 0 n).chi i) = 361)
    (d : ∀ n i, DifferentiableAt ℝ (fun s => density ((q s n).chi i)) 0)
    (start : ∀ n ≤ 1, ∀ i, HasDerivAt (fun s => (q s n).chi i 0) 0 0) :
    ∀ n i, HasDerivAt (fun s => (q s n).chi i 0) 0 0 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact start _ (by decide)
  | one => exact start _ (by decide)
  | more n u v =>
    intro i
    have t := flatVacuum (fun s => q s (n+1)) i (fun s => p s _ _) (c _ _) (d _ _) (v i)
    have w := quietBonds (fun s j => (q s (n+1)).chi j 0) v i
    have h := (((v i).const_mul 2).sub (u i)).add
      ((t.add (w.const_mul 2)).const_mul (((1/19:ℝ):ℂ)^2))
    simp_rw [fun s => forced (free s) n]
    simp only [advance,advanceRow,Carrier.kickSplit]
    simpa using! h

theorem zeroPower {f g : ℝ → ℂ} (hf : HasDerivAt f 0 0) (hg : HasDerivAt g 0 0) :
    HasDerivAt (fun s => Complex.normSq (f s-g s)) 0 0 := by
  simpa [dotR] using! Modes.squaredResponse (hf.fun_sub hg)

theorem quietEnergy (q : ℝ → ℕ → Q)
    (h : ∀ n i, HasDerivAt (fun s => Carrier.amp (q s) n i) 0 0)
    (n : ℕ) (i : CubicSite) :
    HasDerivAt (fun s => Carrier.energy (q s) n i) 0 0 := by
  have edge (d : C19Neighbor) : HasDerivAt
      (fun s => c19Weight d *
        Carrier.linkEnergy (Carrier.amp (q s) n i) (Carrier.amp (q s) (n+1) i)
        (Carrier.amp (q s) n (nb i d)) (Carrier.amp (q s) (n+1) (nb i d))) 0 0 := by
    have p := zeroPower (h n (nb i d)) (h (n+1) i)
    have r := zeroPower (h (n+1) (nb i d)) (h n i)
    simpa [Carrier.linkEnergy] using! (((p.fun_add r).div_const 4).const_mul (c19Weight d))
  have t := (zeroPower (h (n+1) i) (h n i)).const_mul (337/2)
  simpa [Carrier.energy] using! t.fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun d _ => edge d))

theorem vacuumMoment {k : Wave.V} (m : Wave.Mode k) (e : ℝ)
    (q : ℝ → ℕ → Q) (base : q 0 = Wave.history m e)
    (free : ∀ s, Stage1.FreelyEvolves (1/19) (q s))
    (p : ∀ s n i, (q s n).psi i = c3Zero)
    (d : ∀ n i, DifferentiableAt ℝ (fun s => density ((q s n).chi i)) 0)
    (start : ∀ n ≤ 1, ∀ i, HasDerivAt (fun s => (q s n).chi i 0) 0 0)
    (n : ℕ) (A : Patch) (w : CubicSite → ℝ) :
    HasDerivAt (fun s => ∑ i ∈ A, w i * Carrier.energy (q s) n i) 0 0 := by
  have c (t : ℕ) (i : CubicSite) : density ((q 0 t).chi i) = 361 := by
    rw [base]
    exact Wave.carrier_density m _
  have h := quietTransverse q free p c d start
  simpa using! HasDerivAt.fun_sum (u := A)
    (fun i _ => (quietEnergy q h n i).const_mul (w i))

end LightDeflection.Shortcuts
