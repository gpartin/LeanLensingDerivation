import LightDeflection.Mirror
import LightDeflection.Meter
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem currentMirror {q r : History} {b : ℤ} (m : ∀ n, q n = viewed b (r n))
    (n : ℕ) (k : Fin 3) (i : CubicSite) (d : C19Neighbor) :
    current q n k i d = current r n k (mirror b i) (flipDir d) := by
  have f (i j : CubicSite) : feed q n k i j = feed r n k (mirror b i) (mirror b j) := by
    simp only [feed,dp,dc,m]
    rfl
  rw [current,current,f,f,mirroredNeighbor,keepWeight]

theorem windowMirror {q r : History} {b : ℤ} (m : ∀ n, q n = viewed b (r n))
    (D : Patch) (N : ℕ) (k : Fin 3) {axis : C19Neighbor → ℝ} {z : ℝ}
    (par : ∀ d, axis d = z*axis (flipDir d)) :
    window q D N k axis = z * window r (reflected b D) N k axis := by
  unfold window
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [reflected,Finset.sum_image (Function.Involutive.injective (twice b)).injOn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [reading,reading,Finset.mul_sum]
  apply Fintype.sum_equiv flipDir
  intro d
  rw [currentMirror m,par d,mul_assoc]

theorem parity (a : Launch) (e : ℝ) (A : Patch) (c : ℤ)
    {b : ℤ} {s : ℝ} (ok : b = 0 ∨ s = 0)
    (D : Patch) (N : ℕ) (k : Fin 3) :
    contrast a e A c s D N k sideways =
      -contrast a e (reflected b A) c s (reflected b D) N k sideways ∧
    contrast a e A c s D N k forward =
      contrast a e (reflected b A) c s (reflected b D) N k forward := by
  have l : ∀ d, sideways d = -1 * sideways (flipDir d) := by
    intro d
    have h : c19Coord 1 (flipDir d) = c19Coord 2 d ∧ c19Coord 2 (flipDir d) = c19Coord 1 d := by
      revert d; decide
    rw [sideways,sideways,h.1,h.2]; ring
  have f : ∀ d, forward d = 1 * forward (flipDir d) := by
    intro d
    have h : c19Coord 1 (flipDir d) = c19Coord 2 d ∧ c19Coord 2 (flipDir d) = c19Coord 1 d := by
      revert d; decide
    rw [forward,forward,h.1,h.2]; ring
  have x := packetMirror a e A c ok
  have y := packetMirror a e ∅ c ok
  have emp : reflected b ∅ = ∅ := by simp [reflected]
  constructor
  · unfold contrast
    rw [windowMirror x D N k l,windowMirror y D N k l,emp]
    ring
  · unfold contrast
    rw [windowMirror x D N k f,windowMirror y D N k f,emp,one_mul,one_mul]

theorem noBias (a : Launch) (e : ℝ) (c : ℤ) {A D : Patch}
    {b : ℤ} {s : ℝ} (ok : b = 0 ∨ s = 0)
    (hA : reflected b A = A) (hD : reflected b D = D) (N : ℕ) (k : Fin 3) :
    contrast a e A c s D N k sideways = 0 := by
  have h := (parity a e A c ok D N k).1
  rw [hA,hD] at h
  exact eq_zero_of_neg_eq h.symm

end LightDeflection.Dynamic
