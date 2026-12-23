import LightDeflection.Current
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def forward (d : C19Neighbor) : ℝ := -((c19Coord 1 d:ℝ)+c19Coord 2 d)
def sideways (d : C19Neighbor) : ℝ := (c19Coord 2 d:ℝ)-c19Coord 1 d

def reading (q : History) (n : ℕ) (k : Fin 3) (i : CubicSite)
    (axis : C19Neighbor → ℝ) := ∑ d, axis d * current q n k i d

def window (q : History) (D : Patch) (N : ℕ) (k : Fin 3) (axis : C19Neighbor → ℝ) :=
  ∑ n ∈ Finset.range N, ∑ i ∈ D, reading q n k i axis

def contrast (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    (D : Patch) (N : ℕ) (k : Fin 3) (axis : C19Neighbor → ℝ) :=
  window (packet a e A c s) D N k axis - window (packet a e ∅ c s) D N k axis

theorem quiet {q : History} {n : ℕ} {j : CubicSite}
    (h : axial (q (n + 1)) j) (i : CubicSite) : feed q n 0 i j = 0 := by
  simp [feed,pullC,pullP,axialArea h,h.1,adj_formula,dotR]

theorem darkReading (a : Launch) (e : ℝ) (c : ℤ) (s : ℝ)
    (n : ℕ) (i : CubicSite) (axis : C19Neighbor → ℝ) :
    reading (packet a e ∅ c s) n 0 i axis = 0 := by
  have z (i j : CubicSite) : feed (packet a e ∅ c s) n 0 i j = 0 :=
    quiet (dark a e c s _ j) i
  simp [reading,current,z]

theorem transverseOnly (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    (D : Patch) (N : ℕ) (axis : C19Neighbor → ℝ) :
    contrast a e A c s D N 0 axis = window (packet a e A c s) D N 0 axis := by
  simp [contrast,window,darkReading]

def stored (x : Q) (i : CubicSite) :=
  Stage1.onsite (x.psi i) (x.chi i) + ∑ d : C19Neighbor,
    Stage1.bond d (x.psi i) (x.chi i) (x.psi (nb i d)) (x.chi (nb i d))

def remainder (q : History) (n : ℕ) (i : CubicSite) :=
  (∑ k, localWork q n k i) + (stored (q (n+1)) i - stored (q n) i)

theorem energySplit (q : History) (n : ℕ) (i : CubicSite) :
    Stage2.nativeEnergy (q n) (q (n+1)) i =
      (∑ k, motion q n k i) + stored (q n) i := by
  unfold Stage2.nativeEnergy motion kinetic density difference stored nb
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div]
  ring

theorem budget {q : History} (h : Stage1.FreelyEvolves Wave.tick q)
    (N : ℕ) (i : CubicSite) :
    Stage2.nativeEnergy (q N) (q (N+1)) i - Stage2.nativeEnergy (q 0) (q 1) i =
    ∑ n ∈ Finset.range N, (remainder q n i + ∑ k, ∑ d, current q n k i d) := by
  let E := fun n => Stage2.nativeEnergy (q n) (q (n+1)) i
  change E N - E 0 = _
  rw [← Finset.sum_range_sub E N]
  apply Finset.sum_congr rfl
  intro n _
  unfold E
  rw [energySplit,energySplit,add_sub_add_comm,← Finset.sum_sub_distrib]
  simp_rw [ledger h n]
  rw [Finset.sum_add_distrib,remainder]
  ring

end LightDeflection.Dynamic
