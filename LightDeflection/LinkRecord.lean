import LightDeflection.PairLedger
noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev Index := C19Neighbor × C19Neighbor

def active := Finset.univ.filter fun d : C19Neighbor => skew d ≠ 0
def channels : Finset Index := outerThree ×ˢ active

theorem countPairs : channels.card = 42 := by
  rw [channels,Finset.card_product]
  decide

def total (f : Index → ℝ) := ∑ p ∈ channels, f p

theorem measured (j : CubicSite) (F : Reading) :
    project F (screen j) sideways = total (fun p => duo j p.1 p.2 F) := by
  rw [pairedSum,total,channels,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d _
  symm
  apply Finset.sum_subset (Finset.subset_univ active)
  intro v _ h
  have z : skew v = 0 := by simpa [active] using h
  have a : sideways v = -(skew v:ℝ) := by unfold sideways skew; push_cast; ring
  rw [duo,a,z,Int.cast_zero,neg_zero,zero_mul]

/-- At cutoff 3+N keep all entries after tick one except the known direct
χ contribution from layers 2 and 3, which is included in carried. -/
def rest (q : History) (j : CubicSite) (p : Index) (N : ℕ) :=
  (∑ n ∈ Finset.range (N+1), pairTick q j p.1 p.2 (n+2)) -
    duo j p.1 p.2 (halfLink q 2)

theorem firstRest (q : History) (j : CubicSite) (p : Index) :
    rest q j p 0 =
      duo j p.1 p.2 (halfLink q 3) + duo j p.1 p.2 (mixedLink q 2) := by
  rw [rest,Finset.sum_range_one,zero_add,split]
  abel

theorem atCutoff (q : History) (j : CubicSite) (N : ℕ) :
    window q (screen j) (N+3) 0 sideways =
      carried q (screen j) sideways + total (fun p => rest q j p N) := by
  have t (n : ℕ) : Screen.late q j n =
      total (fun p => pairTick q j p.1 p.2 (n+2)) := measured j (current q (n+2) 0)
  have h : halfScreen q (screen j) sideways 2 =
      total (fun p => duo j p.1 p.2 (halfLink q 2)) := measured j (halfLink q 2)
  rw [show N+3 = N+1+2 by rfl, Screen.through,carried,h,earlyTurn]
  simp only [t,total,rest,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s:=Finset.range (N+1))]
  abel

private theorem below {x b c : ℝ} (hx : x ≤ b) (gap : b < -c) : c + x < 0 := by
  linarith

private theorem finiteRecord (f : Index → ℕ → ℝ) (b z : Index → ℝ) (c : ℝ)
    (top : ∀ p ∈ channels, ∀ N, f p N ≤ b p)
    (endAt : ∀ p ∈ channels, Tendsto (f p) atTop (𝓝 (z p)))
    (gap : total b < -c) :
    Tendsto (fun n => c + total (fun p => f p n)) atTop (𝓝 (c + total z)) ∧
      c + total z < 0 ∧ ∀ n, c + total (fun p => f p n) < 0 := by
  have lim : Tendsto (fun n => total (fun p => f p n)) atTop (𝓝 (total z)) :=
    tendsto_finsetSum channels endAt
  have upper (N) : total (fun p => f p N) ≤ total b :=
    Finset.sum_le_sum fun p hp => top p hp N
  exact ⟨lim.const_add c, below (le_of_tendsto lim (Eventually.of_forall upper)) gap,
    fun n => below (upper n) gap⟩

private theorem assemble (W : ℕ → Fin 3 → (C19Neighbor → ℝ) → ℝ) (f : ℕ → ℝ) (L : ℝ)
    (init : W 2 0 sideways < 0) (identity : ∀ n, W (n+3) 0 sideways = f n)
    (hl : Tendsto f atTop (𝓝 L) ∧ L < 0 ∧ ∀ n, f n < 0) :
    (∃ T, Tendsto (fun n => W n 0 sideways) atTop (𝓝 T) ∧ T < 0) ∧ ∀ n, W (n+2) 0 sideways < 0 := by
  refine ⟨⟨L,?_,hl.2.1⟩,?_⟩
  · apply (tendsto_add_atTop_iff_nat 3).mp
    exact hl.1.congr' (Eventually.of_forall fun n => (identity n).symm)
  · rintro (_|n)
    · exact init
    · rw [show n.succ+2 = n+3 by rfl,identity]
      exact hl.2.2 n

attribute [local irreducible] window carried rest total

/-- Each link's signed running total may oscillate or be conditionally
convergent. No infinite sum of absolute currents is required. -/
theorem signedTest (q : History) (j : CubicSite) (b z : Index → ℝ)
    (early : window q (screen j) 2 0 sideways < 0)
    (top : ∀ p ∈ channels, ∀ N, rest q j p N ≤ b p)
    (endAt : ∀ p ∈ channels, Tendsto (rest q j p) atTop (𝓝 (z p)))
    (gap : total b < -carried q (screen j) sideways) :
    persistentSide q j := by
  unfold persistentSide passed
  exact assemble (window q (screen j))
    (fun n => carried q (screen j) sideways + total (fun p => rest q j p n))
    (carried q (screen j) sideways + total z) early (atCutoff q j)
    (finiteRecord (rest q j) b z (carried q (screen j) sideways) top endAt gap)

end LightDeflection.Dynamic.Links
