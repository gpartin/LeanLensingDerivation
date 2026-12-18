import LightDeflection.FirstPlane
import LightDeflection.FlightReturn

/-! Positive transverse-channel work across an arbitrary downstream
cut, separated from signed net work and from return crossings. -/
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (j : CubicSite)

theorem reached (n : ℕ) : nose j n ∈ reach (tandem j) n := by
  induction n with
  | zero => simp [nose,tandem,reach]
  | succ n ih =>
    rw [reach,expand,nextNose]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_,ih,Finset.mem_image.mpr ⟨17,Finset.mem_univ _,rfl⟩⟩)

theorem findSeed (n : ℕ) : (back^[n]) (nose j n) = j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nextNose,Function.iterate_succ_apply,show back (lead (nose j n)) = nose j n
      from reverseSite _ 17,ih]

def piece (s : ℝ) (n : ℕ) := current (lit (pair a e j) s) n 0 (nose j (n+1)) 14

private theorem oneForward {q : History} {n : ℕ} {i : CubicSite}
    (pos : 0 < reading q n 0 i forward) (now : axial (q (n+1)) i)
    (other : ∀ d, d ≠ 14 → axial (q (n+1)) (nb i d)) : 0 < current q n 0 i 14 := by
  have off (d) (hd : d ≠ 14) : current q n 0 i d = 0 := by
    rw [current,quiet now,quiet (other d hd)]
    ring
  rw [reading,Finset.sum_eq_single (14 : C19Neighbor)] at pos
  · exact pos_of_mul_pos_right pos (show 0 ≤ forward 14 by norm_num [forward,c19Coord])
  · intro d _ hd; rw [off d hd,mul_zero]
  · simp

private theorem reduceTip (q : History) (A : Patch) (c : ℤ)
    (tip : ∀ (n : ℕ) (i : CubicSite), depth i = c+2*((n:ℤ)+1) → (back^[n+1]) i ∈ A →
      let p := q
      reading p n 0 i sideways = 0 ∧ reading p n 0 i forward = motion p (n+1) 0 i ∧
      0 < reading p n 0 i forward)
    (axis : ∀ n : ℕ, ∀ i, c+2*(n:ℤ) < depth i → axial (q (n+1)) i) :
    ∀ (n : ℕ) (i : CubicSite), depth i = c+2*((n:ℤ)+1) → (back^[n+1]) i ∈ A →
      0 < current q n 0 i 14 := by
  intro n i hi seed
  refine oneForward (q:=q) (i:=i) (n:=n) (tip n i hi seed).2.2 (axis n i (by omega)) ?_
  intro d hd
  exact axis n _ (by rw [stepDepth]; have := (bounds d).2.2 hd; omega)

set_option maxHeartbeats 1800000 in
theorem illuminated (A : Patch) (c : ℤ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ (n : ℕ) (i : CubicSite), depth i = c + 2*((n:ℤ)+1) → (back^[n+1]) i ∈ A →
      0 < current (packet a e A c s) n 0 i 14 := by
  filter_upwards [environment,firstDirection a e A c] with s hb hf
  exact reduceTip (packet a e A c s) A c hf (packetCone a e A c hb.1)

set_option maxHeartbeats 600000 in
theorem linkLit :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n, 0 < piece a e j s n := by
  filter_upwards [illuminated a e (tandem j) (depth j)] with s h
  intro n
  unfold piece lit pair
  exact h n (nose j (n+1)) (by simp [atDepth]) (by rw [findSeed]; exact (tandemTip _).1)

def channel (r : Run) (s : ℝ) (N : ℕ) : Bond := fun i d =>
  ∑ n ∈ Finset.range N, plus (current (lit r s) n 0 i d)

def received (r : Run) (t : ℤ) (s : ℝ) (N : ℕ) :=
  plane (reach r.A (N+1)) t mass (channel r s N)

set_option maxHeartbeats 900000 in
theorem grossLower (s : ℝ) (n N : ℕ) (hn : n < N) (t : ℤ)
    (h : depth j + 2*(n:ℤ) < t) (k : t ≤ depth j + 2*((n:ℤ)+1)) :
    piece a e j s n ≤ received (pair a e j) t s N := by
  let i := nose j (n+1)
  have hi : depth i = depth j + 2*((n:ℤ)+1) := by simp [i,atDepth]
  have h1 : t ≤ depth i := by omega
  have h2 : depth (nb i 14) < t := by
    change depth (back i) < t
    rw [retreat]; omega
  have pos (l : CubicSite) (d) : 0 ≤ channel (pair a e j) s N l d :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  have cmp (l : CubicSite) (d) :
      0 ≤ if t ≤ depth l ∧ depth (nb l d) < t then
        mass l d * channel (pair a e j) s N l d else 0 := by
    split
    · rw [mass,one_mul]; exact pos _ _
    · exact le_rfl
  have mem : i ∈ reach (pair a e j).A (N+1) :=
    reachMono (tandem j) (show n+1 ≤ N+1 by omega) (reached j _)
  unfold received plane
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun d _ => cmp l d)) mem)
  refine le_trans ?_ (Finset.single_le_sum (fun d _ => cmp i d) (Finset.mem_univ 14))
  simp only [show t ≤ depth i ∧ depth (nb i 14) < t from ⟨h1,h2⟩,mass,one_mul]
  exact le_trans (le_max_left _ 0) (Finset.single_le_sum
    (fun m _ => show 0 ≤ plus (current (lit (pair a e j) s) m 0 i 14) from le_max_right _ _)
    (Finset.mem_range.mpr hn))

theorem everyPlane :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ t : ℤ, depth j < t →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, δ ≤ received (pair a e j) t s N := by
  filter_upwards [linkLit a e j] with s hs
  intro t ht
  let n := (t - depth j - 1).toNat / 2
  refine ⟨_,hs n,?_⟩
  filter_upwards [eventually_gt_atTop n] with N hn
  exact grossLower a e j s n N hn t (by unfold n; omega) (by unfold n; omega)

end LightDeflection.Dynamic.Flyby
