import LightDeflection.SignedTail
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- A projection of the field rows. The bound need not hold for the
projected work, but its norm estimate is a lower bound on the full one. -/
def retain (k : Fin 3) (L : Rows) : Rows := fun c i => if k ≤ c then L c i else 0

theorem retainSize (E : Patch) (k : Fin 3) (L : Rows) :
    size E (retain k L) ≤ size E L := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro c _
  apply Finset.sum_le_sum
  intro i _
  by_cases h : k ≤ c
  · simp [retain,h]
  · simpa [retain,h] using Complex.normSq_nonneg (L c i)

private theorem smaller (E : Patch) (L V R W : Rows) :
    envelope E (retain 1 L) (retain 2 V) (retain 1 R) (retain 2 W) ≤ envelope E L V R W := by
  have add (k : Fin 3) (a b : Rows) : retain k a + retain k b = retain k (a+b) := by
    funext c i
    by_cases h : k ≤ c <;> simp [retain,h]
  have sub (k : Fin 3) (a b : Rows) : retain k a - retain k b = retain k (a-b) := by
    funext c i
    by_cases h : k ≤ c <;> simp [retain,h]
  simp only [envelope,add,sub]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact add_le_add (mul_le_mul (retainSize _ _ _) (retainSize _ _ _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (mul_le_mul (retainSize _ _ _)
      (retainSize _ _ _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

def basePull (q : History) (j : CubicSite) (n : ℕ) := retain 1 (pullRows q j n 0)
def baseMove (q : History) (n : ℕ) := retain 2 (moves q n 0 0 0)

def floorCap (q : History) (j : CubicSite) (n : ℕ) :=
  envelope (expand (screen j)) (basePull q j n) (baseMove q n)
    (basePull (Screen.swap j q) j n) (baseMove (Screen.swap j q) n)

set_option maxHeartbeats 650000 in
theorem unavoidable (q : History) (j : CubicSite) (n : ℕ) (α β μ : ℝ) :
    floorCap q j n ≤ cap q j n α β μ := by
  have l (x : History) : retain 1 (pullRows x j n β) = basePull x j n := by
    funext c i
    fin_cases c <;> simp [retain,basePull,pullRows,loads] <;> rfl
  have v (x : History) : retain 2 (moves x n α β μ) = baseMove x n := by
    funext c i
    fin_cases c <;> simp [retain,baseMove,moves,motionRows]
  unfold cap
  refine le_trans ?_ (smaller _ _ _ _ _)
  rw [l,v,l,v]
  exact le_rfl

def floorRate (q : ℝ → History) (j : CubicSite) (n : ℕ) :=
  coefficient (expand (screen j)) (fun s => basePull (q s) j n) (fun s => baseMove (q s) n)
    (fun s => basePull (Screen.swap j (q s)) j n) (fun s => baseMove (Screen.swap j (q s)) n)

private theorem smooth {L : ℝ → Rows} (k : Fin 3) (h : regularRows L) :
    regularRows (fun s => retain k (L s)) := by
  intro c i
  by_cases hc : k ≤ c
  · simpa only [retain,ite_eq_left hc] using h c i
  · simp only [retain,ite_eq_right hc]
    exact differentiableAt_const _

theorem floorLimit (q : ℝ → History) (j : CubicSite) (n : ℕ)
    (h : ∀ n, regular (fun s => q s n)) (z : Screen.swap j (q 0) = q 0) :
    Tendsto (fun s => floorCap (q s) j n / s) (𝓝[>] 0) (𝓝 (floorRate q j n)) := by
  have t (k) : regular (fun s => Screen.swap j (q s) k) :=
    ⟨fun i c => (h k).1 (mirror (lateral j) i) c,
     fun i c => (h k).2 (mirror (lateral j) i) c⟩
  refine normalized (expand (screen j))
    (L:=fun s => basePull (q s) j n) (V:=fun s => baseMove (q s) n)
    (R:=fun s => basePull (Screen.swap j (q s)) j n)
    (W:=fun s => baseMove (Screen.swap j (q s)) n)
    (smooth 1 (loadSmooth (h (n+3)) _ _)) (smooth 2 (motionSmooth (h (n+2)) (h (n+3)) _ _ _))
    (smooth 1 (loadSmooth (t (n+3)) _ _)) (smooth 2 (motionSmooth (t (n+2)) (t (n+3)) _ _ _))
    ?_ ?_ <;> rw [z]

attribute [local irreducible] along cap floorCap floorRate earlyTurn

/-- The same source interval excludes every row choice, even choices
that vary with source strength. -/
theorem universalFloor (a : Launch) (e : ℝ) (j : CubicSite) (hj : 2 ≤ lateral j)
    (n : ℕ) (b : ℝ) (big : b * margin a j < floorRate (along a e j) j n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ α β μ : ℝ,
      b * (-earlyTurn (along a e j s) j) < cap (along a e j s) j n α β μ := by
  have regularity : ∀ k, regular (fun s => along a e j s k) := by
    unfold along
    exact packetSmooth a e (tandem j) (depth j)
  have z : Screen.swap j (along a e j 0) = along a e j 0 := by
    unfold along
    funext k
    have m := packetMirror a e (tandem j) (depth j) (b:=lateral j) (s:=0) (Or.inr rfl) k
    rw [tandemSymmetry] at m
    exact m.symm
  have p := ((firstRate a e hj).const_mul b).eventually_lt
    (floorLimit _ j n regularity z) big
  filter_upwards [p,self_mem_nhdsWithin] with s lt pos α β μ
  rw [← mul_div_assoc] at lt
  exact ((div_lt_div_iff_of_pos_right (show 0<s from pos)).mp lt).trans_le
    (unavoidable _ j n α β μ)

end LightDeflection.Dynamic.Links.Collective
