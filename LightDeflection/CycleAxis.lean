import LightDeflection.CyclePhase
import LightDeflection.TipRadius
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

theorem beforeRotation (n m t : ℕ) (hm : m ≤ 2*n) (h : t < m) :
    axisC n (t+1) (2*m) = alpha^(t+1)*(radius0:ℂ) ∧
    axisP n (t+1) (2*m) = beta^(t+1)*(pop0:ℂ) := by
  let p := testShot 76 n
  let i := p.station m
  have hi : depth p.j + 2*(t:ℤ) < depth i := by unfold i; rw [p.rangeLaw]; omega
  have f := (cone (cut:=depth p.j)
    (show Stage1.FreelyEvolves Wave.tick (source p.a p.e p.F) from free _ _ _)
    (point_histories.self_of_nhds.1) t i).2 hi
  obtain ⟨u,v⟩ := stationExact 76 n m t hm (by omega)
  have c : (p.run (t+1)).chi i = (Stage2.history 0 (t+1)).chi i := f.2
  have d : (p.run (t+1)).psi i = (Stage2.history 0 (t+1)).psi i := f.1
  exact ⟨(congrFun v.symm 2).trans ((congrFun c 2).trans (ambient i _).1),
    (congrFun u.symm 2).trans ((congrFun d 2).trans (ambient i _).2)⟩

theorem frontSlip (n m : ℕ) (hm : 0 < m) (h : m ≤ 2*n) :
    slipC n m (2*m) = Dynamic.gain^m * tipShift (testShot 76 n) 0 ∧
    slipP n m (2*m) = 0 := by
  let p := testShot 76 n
  have e : axisC n m (2*m) = alpha^m*(radius0:ℂ) ∧
      axisP n m (2*m) = beta^m*(pop0:ℂ) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact beforeRotation n (k+1) k h (by omega)
  obtain ⟨a,b⟩ := stationExact 76 n m m h (by omega)
  have q : axisP n (m+1) (2*m) = (Stage2.history 0 (m+1)).psi (p.station m) 2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact (congrFun a.symm 2).trans (stepTip p k).matter
  have t : axisC n (m+1) (2*m) = tipAxis p m := congrFun b.symm 2
  rw [slipC,slipP,e.1,e.2,t,q,← axialDecay]
  change tipAxis p m - _ = tipShift p m ∧ _
  rw [tipShift,(ambient _ _).1,(ambient _ _).2,pow_succ',pow_succ']
  constructor <;> ring

end LightDeflection.Receiver
