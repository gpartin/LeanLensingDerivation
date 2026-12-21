import LightDeflection.EmptyLight
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Matter LightDeflection.Shortcuts
open LightDeflection.Dynamic.Flyby

theorem flatPair {f g : ℝ → ℂ}
    (u : HasDerivAt f 0 0) (v : HasDerivAt g 0 0) :
    HasDerivAt (fun s => dotR (f s) (g s)) 0 0 := by
  have w := zeroPower u v
  have x := zeroPower u (hasDerivAt_const (0:ℝ) (0:ℂ))
  have y := zeroPower v (hasDerivAt_const (0:ℝ) (0:ℂ))
  have a := ((x.fun_add y).fun_sub w).div_const 2
  simp only [sub_zero,add_zero,zero_div] at a
  apply a.congr_of_eventuallyEq
  filter_upwards with s
  simp [dotR,Complex.normSq_apply,Complex.mul_re]
  ring

theorem flowFlat (a : Launch) (e : ℝ) (A : Patch) (n : ℕ) (i : CubicSite)
    (h : safe A (n+2) i) (d : C19Neighbor) :
    HasDerivAt (fun s => Carrier.flow (probe a e P s) n i d) 0 0 := by
  have x := (exteriorWave a e A n i h.1.1).1
  obtain ⟨y,z⟩ := exteriorWave a e A (n+1) i h.1
  have u := (exteriorWave a e A n (nb i d) (h.2 d).1).1
  obtain ⟨v,w⟩ := exteriorWave a e A (n+1) (nb i d) (h.2 d)
  have zx := z.fun_sub x
  have wu := w.fun_sub u
  rw [sub_zero] at zx wu
  have f := ((flatPair v zx).fun_sub (flatPair y wu)).div_const 2
  have p := hasDerivAt_const (0:ℝ) (0:ℂ)
  have g := ((((zeroPower w p).fun_sub (zeroPower u p)).fun_sub
    (zeroPower z p)).fun_add (zeroPower x p)).div_const 4
  simpa [Carrier.flow,Carrier.flux,Carrier.amp] using! ((f.fun_add g).const_mul (c19Weight d))

theorem energyFlat (a : Launch) (e : ℝ) (A : Patch) (n : ℕ) (i : CubicSite)
    (h : safe A (n+1) i) :
    HasDerivAt (fun s => Carrier.energy (probe a e P s) n i) 0 0 := by
  apply (quietEnergy (probe a e tailP) (transverseFlat a e) n i).congr_of_eventuallyEq
  filter_upwards with s
  have c := coneAgreement a e s A n i h.1
  have d (j) := coneAgreement a e s A n _ (h.2 j)
  simp only [Carrier.energy,Carrier.amp,c.1.2,c.2.2,fun j => (d j).1.2,fun j => (d j).2.2]

end LightDeflection.EmptyFar
