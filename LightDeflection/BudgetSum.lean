import LightDeflection.BudgetEdge
import LightDeflection.BudgetFeed
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed

def spanWidth (N z : ℕ) := 2*N+3+z

def launchedStore (n N : ℕ) :=
  (2*(N:ℝ)+4) * unitCost (pitchStep n) + 10 -
    8*storedCost (pitchStep n) 1 - 2*storedCost (pitchStep n) 2

theorem stackJoin (f : ℤ → ℝ) (l : ℤ) (v w : ℕ) :
    stack f l (v+w) = stack f l v + stack f (l+v) w := by
  simp [stack,Finset.sum_range_add,add_assoc]

theorem startSum (n N z : ℕ) (hz : 3 ≤ z) :
    stack (localStore n 0) (upstreamCut N) (spanWidth N z) = launchedStore n N := by
  have a : stack (localStore n 0) (upstreamCut N) (2*N+2) =
      ((2*N+2:ℕ):ℝ) * unitCost (pitchStep n) := by
    have e (j) (hj : j ∈ Finset.range (2*N+2)) :
        localStore n 0 (upstreamCut N+j) = unitCost (pitchStep n) := by
      apply uniformStart
      unfold upstreamCut
      have := Finset.mem_range.mp hj
      omega
    rw [stack,Finset.sum_congr rfl e,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have b : stack (localStore n 0) 3 (z-3) = 0 :=
    Finset.sum_eq_zero (fun j _ => darkStart _ _ (by omega))
  rw [show spanWidth N z = (2*N+2)+(4+(z-3)) by unfold spanWidth; omega,stackJoin,a,
    show upstreamCut N + ((2*N+2:ℕ):ℤ) = -1 by unfold upstreamCut; omega,stackJoin,
    show (-1:ℤ)+(↑(4:ℕ):ℤ) = 3 by norm_num,b]
  have g : stack (localStore n 0) (-1) 4 =
      localStore n 0 (-1) + localStore n 0 0 + localStore n 0 1 + localStore n 0 2 := by
    norm_num [stack,Finset.sum_range_succ]
  rw [g,incidentEdge,(occupiedEdge n).1,(occupiedEdge n).2,launchedStore]
  push_cast
  ring

def available (n N : ℕ) := (N:ℝ)*inputRate (pitchStep n) + launchedStore n N

theorem exactBudget (n N z : ℕ) (hz : 3 ≤ z) :
    netCut n N z + stack (localStore n N) (upstreamCut N) (spanWidth N z) -
      supply n N (upstreamCut N) (spanWidth N z) = available n N := by
  have u := stackLaw n N (upstreamCut N) (spanWidth N z)
  rw [show upstreamCut N + (spanWidth N z : ℤ) = z by unfold upstreamCut spanWidth; omega,
    cleanEntry,startSum n N z hz] at u
  exact u

end LightDeflection.Receiver
