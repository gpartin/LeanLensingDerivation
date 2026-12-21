import LightDeflection.TipAlgebra
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def leadC (p : Shot) (m : ℕ) := (p.run (m+1)).chi (p.station m) 0
def leadP (p : Shot) (m : ℕ) := (p.run (m+1)).psi (p.station m) 0

theorem stepTip (p : Shot) (m : ℕ) :
    Arrival p.run (Stage2.history 0) m (p.station (m+1)) :=
  atTip p.a p.e p.F (depth p.j) environment.self_of_nhds.1 m _
    (by rw [p.rangeLaw]; omega)

theorem backStation (p : Shot) (m : ℕ) :
    back (p.station (m+1)) = p.station m := LightDeflection.Matter.tipBack _ _

theorem seedMatter (p : Shot) : (p.run 1).psi (p.station 0) = 0 := by
  have h := p.rangeLaw 0
  simp only [Nat.cast_zero,mul_zero,add_zero] at h
  simp [Shot.run,packet,cross,evolve,Dynamic.join,h,source,prepared]

theorem inputCap (p : Shot) (m : ℕ) (h : ‖leadP p m‖ ≤ ‖leadC p m‖) :
    let b := (Stage2.history 0 (m+1)).psi (p.station (m+1)) 2
    Complex.normSq (b * leadC p m - W (p.run (m+1)) (p.station m) 1) ≤
      361 * Complex.normSq (leadC p m) := by
  intro b
  have u : ‖(p.run (m+1)).chi (p.station m) 2‖ ≤ 19 :=
    (spot p.a p.e p.F _ environment.self_of_nhds.1 m _ (p.rangeLaw m) (p.litPath m)).1.small
  have e : W (p.run (m+1)) (p.station m) 1 =
      leadC p m * (p.run (m+1)).psi (p.station m) 2 -
      (p.run (m+1)).chi (p.station m) 2 * leadP p m := rfl
  rw [e]
  cases m with
  | zero =>
    have a : leadP p 0 = 0 := by unfold leadP; rw [seedMatter]; rfl
    have r : Complex.normSq b ≤ 361 := by
      unfold b
      rw [(ambient _ _).2,map_mul,map_pow,norm_unit reference_rotors.2.1,
        one_pow,one_mul,Complex.normSq_ofReal]
      nlinarith [reference_data.2.2.1,reference_data.2.2.2.1]
    simp only [Nat.zero_add,seedMatter,a,Pi.zero_apply,mul_zero,sub_zero,map_mul]
    exact mul_le_mul_of_nonneg_right r (Complex.normSq_nonneg _)
  | succ m =>
    have a : (p.run (m+2)).psi (p.station (m+1)) 2 = b := by
      rw [(stepTip p m).matter]
      unfold b
      rw [(ambient _ _).2,(ambient _ _).2]
    rw [a,mul_comm b,sub_sub_cancel,map_mul]
    apply mul_le_mul _ _ (Complex.normSq_nonneg _) (by norm_num)
    · exact (sqCap u).trans (by norm_num)
    · rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2

end LightDeflection.Receiver
