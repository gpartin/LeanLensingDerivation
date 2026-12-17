import LightDeflection.Tip
import LightDeflection.Meter
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem silentSite {q : History} {n : ℕ} {i : CubicSite}
    (h : Stage1.FreelyEvolves Wave.tick q) (prev : axial (q n) i)
    (now : axial (q (n+1)) i) :
    motion q (n+1) 0 i = 2 * ∑ d, current q n 0 i d := by
  have no (j : CubicSite) : feed q n 0 j i = 0 := quiet now j
  have none : motion q n 0 i = 0 := by
    simp [motion,kinetic,prev.1,prev.2.2.1,now.1,now.2.2.1]
  have localEq : localWork q n 0 i = ∑ d, current q n 0 i d := by
    have z : onC (q (n+1)) i 0 = 0 := by simp [onC,now.1]
    have y : onP (q (n+1)) i 0 = 0 := by simp [onP,now.2.2.1]
    simp [localWork,current,no,z,y,dotR,mul_div_assoc]
  have e := ledger h n 0 i
  rw [none,sub_zero,localEq,← two_mul] at e
  exact e

theorem direct {q : History} {n : ℕ} {i : CubicSite}
    (h : Stage1.FreelyEvolves Wave.tick q) (prev : axial (q n) i)
    (now : axial (q (n+1)) i)
    (near : ∀ d, d ≠ 14 → axial (q (n+1)) (nb i d)) :
    reading q n 0 i sideways = 0 ∧ reading q n 0 i forward = motion q (n+1) 0 i := by
  have none (d : C19Neighbor) (hd : d ≠ 14) : current q n 0 i d = 0 := by
    rw [current,quiet now,quiet (near d hd)]
    ring
  have only (a : C19Neighbor → ℝ) : reading q n 0 i a = a 14*current q n 0 i 14 := by
    rw [reading,Finset.sum_eq_single (14 : C19Neighbor)]
    · intro d _ hd; rw [none d hd,mul_zero]
    · simp
  rw [only,only,silentSite h prev now,Finset.sum_eq_single (14 : C19Neighbor)]
  · norm_num [forward,sideways,c19Coord]
  · exact fun d _ hd => none d hd
  · simp

theorem bright {q : History} {n : ℕ} {i : CubicSite}
    (now : axial (q (n+1)) i) (lit : Live (q (n+2)) i) :
    0 < motion q (n+1) 0 i := by
  simp only [motion,kinetic,now.1,now.2.2.1,sub_zero,Complex.normSq_eq_norm_sq]
  rcases lit.signal with h | h <;> positivity

theorem directBright {q : History} {n : ℕ} {i : CubicSite}
    (h : Stage1.FreelyEvolves Wave.tick q) (prev : axial (q n) i)
    (now : axial (q (n+1)) i)
    (near : ∀ d, d ≠ 14 → axial (q (n+1)) (nb i d))
    (lit : Live (q (n+1+1)) i) :
    reading q n 0 i sideways = 0 ∧ reading q n 0 i forward = motion q (n+1) 0 i ∧
    0 < reading q n 0 i forward := by
  have v := direct h prev now near
  exact ⟨v.1, v.2, lt_of_lt_of_eq (bright (n:=n) now lit) v.2.symm⟩

/-- The first arrival has positive forward work and zero lateral work even
off axis. No flat matching law or eikonal transport premise is used. -/
theorem firstDirection (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ (n : ℕ) (i : CubicSite),
    depth i = c+2*((n:ℤ)+1) → (back^[n+1]) i ∈ A →
      let q := packet a e A c s
      reading q n 0 i sideways = 0 ∧
      reading q n 0 i forward = motion q (n+1) 0 i ∧
      0 < reading q n 0 i forward := by
  filter_upwards [environment] with s hs
  intro n i hi lit
  refine directBright (n:=n) (i:=i) (launched a e A c s)
    (oldAxial a e A c hs.1 n i hi) (packetCone a e A c hs.1 n i (by omega)) ?_
    (spot a e A c hs.1 (n+1) i (by omega) lit).1
  intro d hd
  refine packetCone a e A c hs.1 n (nb i d) ?_
  rw [stepDepth]
  have := (bounds d).2.2 hd
  omega

end LightDeflection.Dynamic
