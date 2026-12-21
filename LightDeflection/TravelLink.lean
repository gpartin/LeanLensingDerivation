import LightDeflection.LaterPassage
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def contrast (n k : ℕ) (z : ℤ) :=
  8 * valueAt n k (z-1) + valueAt n k (z-2) - 9 * valueAt n k z

def swing (n k : ℕ) (z : ℤ) := valueAt n (k+2) z - valueAt n k z

def contactTerm (n k : ℕ) (z : ℤ) :=
  9 * dotR (valueAt n k z) (valueAt n (k+1) z) +
    dotR (valueAt n (k+1) z) (contrast n k z) +
    dotR (valueAt n k z) (contrast n (k+1) z)

def aligned (n k : ℕ) (z : ℤ) := dotR (swing n k z) (contrast n (k+1) z)

theorem directStep (n k : ℕ) (z : ℤ) :
    direct n k z = aligned n k z + contactTerm n k z - contactTerm n (k+1) z := by
  have a : behind n k z = contrast n k z - contrast n (k+2) z +
      9*(valueAt n k z - valueAt n (k+2) z) := by unfold behind contrast; ring
  rw [direct,a]
  simp [aligned,swing,contactTerm,dotR,Complex.mul_re]
  ring

def edgeDebit (n N : ℕ) (z : ℤ) := contactTerm n N z - contactTerm n 0 z

theorem directTrace (n N : ℕ) (z : ℤ) :
    (∑ k ∈ Finset.range N, direct n k z) =
      (∑ k ∈ Finset.range N, aligned n k z) - edgeDebit n N z := by
  have e (k : ℕ) : direct n k z = aligned n k z -
      (contactTerm n (k+1) z - contactTerm n k z) := by rw [directStep]; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun k => contactTerm n k z)]
  rfl

theorem passesIff (n D : ℕ) (z : ℤ) :
    passes D n z ↔ edgeDebit n (D*n) z + max 0 (-other n (D*n) z) <
        ∑ k ∈ Finset.range (D*n), aligned n k z := by
  have a := directSum n (D*n) z
  rw [directTrace] at a
  rw [passes,directTrace,add_max,max_lt_iff]
  constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith only [a,u,v]

end LightDeflection.Receiver
