import LightDeflection.FlightScale
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def nose (j : CubicSite) (n : ℕ) := (lead^[n]) j

theorem nextNose (j : CubicSite) (n : ℕ) : nose j (n+1) = lead (nose j n) :=
  Function.iterate_succ_apply' lead n j

theorem atDepth (j : CubicSite) (n : ℕ) : depth (nose j n) = depth j + 2*(n:ℤ) := by
  induction n with
  | zero => simp [nose]
  | succ n ih => rw [nextNose,leadDepth,ih]; omega

theorem outermost (j : CubicSite) (n : ℕ) {i : CubicSite}
    (h : i ∈ reach (tandem j) n) (hi : depth j + 2*(n:ℤ) ≤ depth i) : i = nose j n := by
  induction n generalizing i with
  | zero =>
    rcases (Finset.mem_insert.mp h) with rfl|hx
    · rfl
    · rw [Finset.mem_singleton.mp hx,retreat] at hi
      omega
  | succ n ih =>
    rw [reach,expand,Finset.mem_union] at h
    rcases h with h|h
    · have := narrow j h
      have := abs_nonneg (lateral i-lateral j)
      omega
    obtain ⟨k,hk,l⟩ := Finset.mem_biUnion.mp h
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp l
    rw [stepDepth,← rise] at hi
    have one := narrow j hk
    have two := abs_nonneg (lateral k-lateral j)
    have three : rise d ≤ 2 := (bounds d).2.1
    have only : d = 17 := (show ∀ d, rise d = 2 → d = 17 by decide) d (by omega)
    rw [nextNose,only,ih hk (by omega)]
    rfl

variable (a : Launch) (e : ℝ) (j : CubicSite)

set_option maxHeartbeats 900000 in
theorem edgeReduction (s : ℝ) (N : ℕ) :
    scan (pair a e j) (station j N) mass s N =
      transfer (pair a e j) s N (nose j (N+1)) 14 := by
  let i := nose j (N+1)
  let R := reach (tandem j) (N+1)
  have hi : depth i = station j N := by simp [i,atDepth,station]
  have h (l) (hl : l ∈ reach (tandem j) N) : depth l < station j N := by
    have := narrow j hl
    have := abs_nonneg (lateral l-lateral j)
    unfold station
    omega
  rw [complete (pair a e j) (station j N) mass s N (D:=insert i R) (show R ⊆ insert i R from Finset.subset_insert _ _),plane,
    Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single (14:C19Neighbor)]
    · have hl : depth (nb i 14) < station j N := by
        change depth (back i) < _
        rw [retreat,hi]
        omega
      simp only [show station j N ≤ depth i ∧ depth (nb i 14) < station j N from ⟨hi.ge,hl⟩,mass,one_mul]
      rfl
    · intro d _ hd
      have hn : nb i d ∉ reach (tandem j) N := by
        intro hk
        have x := narrow j hk
        have z := abs_nonneg (lateral (nb i d)-lateral j)
        have step := (bounds d).2.2 hd
        unfold station at hi
        rw [stepDepth] at x
        omega
      have z := untouched (pair a e j) s N i d (fun m => (h i m).ne hi) hn
      simp [z]
    · simp
  · intro l hl ne
    have no : ¬station j N ≤ depth l := by
      intro p
      exact ne (outermost j (N+1) ((Finset.mem_insert.mp hl).resolve_left ne)
        (by simpa [station] using p))
    simp [no]
  · simp

theorem lastLink (s : ℝ) (n : ℕ) :
    let q := lit (pair a e j) s
    let u := blank (pair a e j) s
    let i := nose j (n+2)
    scan (pair a e j) (station j (n+1)) mass s (n+1) =
      ∑ k, (current q n k i 14 - current u n k i 14) := by
  intro q u i
  have out : i ∉ reach (tandem j) (n+1) := by
    intro h
    have x := narrow j h
    have y := abs_nonneg (lateral i-lateral j)
    rw [show depth i = _ from atDepth j (n+2)] at x
    omega
  have z := outside (pair a e j) s n i out 14
  rw [edgeReduction,transfer,Finset.sum_range_succ]
  unfold transfer at z
  rw [z,zero_add]

end LightDeflection.Dynamic.Flyby
