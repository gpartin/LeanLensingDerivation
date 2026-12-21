import LightDeflection.ForceSlope
import LightDeflection.CollectiveBound
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def firstOrder (q : ℝ → History) (j : CubicSite) (n : ℕ) (α β μ : ℝ) :=
  coefficient (expand (screen j))
    (fun s => pullRows (q s) j n β) (fun s => moves (q s) n α β μ)
    (fun s => pullRows (Screen.swap j (q s)) j n β)
    (fun s => moves (Screen.swap j (q s)) n α β μ)

theorem firstOrderLimit {q : ℝ → History} (j : CubicSite) (n : ℕ) (α β μ : ℝ)
    (h : ∀ n, regular (fun s => q s n))
    (z : Screen.swap j (q 0) = q 0) :
    Tendsto (fun s => cap (q s) j n α β μ / s) (𝓝[>] 0)
      (𝓝 (firstOrder q j n α β μ)) := by
  have t (k) : regular (fun s => Screen.swap j (q s) k) :=
    ⟨fun i c => (h k).1 (mirror (lateral j) i) c,
     fun i c => (h k).2 (mirror (lateral j) i) c⟩
  refine normalized (expand (screen j))
    (L:=fun s => pullRows (q s) j n β) (V:=fun s => moves (q s) n α β μ)
    (R:=fun s => pullRows (Screen.swap j (q s)) j n β)
    (W:=fun s => moves (Screen.swap j (q s)) n α β μ)
    (loadSmooth (h (n+3)) _ _) (motionSmooth (h (n+2)) (h (n+3)) _ _ _)
    (loadSmooth (t (n+3)) _ _) (motionSmooth (t (n+2)) (t (n+3)) _ _ _)
    ?_ ?_ <;> rw [z]

variable (a : Launch) (e : ℝ) (j : CubicSite) (n : ℕ) (α β μ : ℝ)

theorem launchLimit :
    Tendsto (fun s => cap (along a e j s) j n α β μ / s) (𝓝[>] 0)
      (𝓝 (firstOrder (along a e j) j n α β μ)) := by
  apply firstOrderLimit j n α β μ (q:=along a e j) (packetSmooth a e (tandem j) (depth j))
  funext k
  have m := packetMirror a e (tandem j) (depth j) (b:=lateral j) (s:=0) (Or.inr rfl) k
  rw [tandemSymmetry] at m
  exact m.symm

theorem relativeLimit (hj : 2 ≤ lateral j) :
    Tendsto (fun s => cap (along a e j s) j n α β μ / (-earlyTurn (along a e j s) j))
      (𝓝[>] 0) (𝓝 (firstOrder (along a e j) j n α β μ / margin a j)) := by
  apply ((launchLimit a e j n α β μ).div (firstRate a e hj) (marginPos a hj).ne').congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_div_div_cancel_right₀ (ne_of_gt (show 0<s from hs)) _ _

private theorem compare {x y s k : ℝ} (pos : 0 < s) (h : 10 * (x/s) < k * (y/s)) :
    10*x ≤ k*y := by
  rw [← mul_div_assoc,← mul_div_assoc] at h
  exact ((div_lt_div_iff_of_pos_right pos).mp h).le

attribute [local irreducible] cap earlyTurn window along screen firstOrder

theorem nativeThird (hj : 2 ≤ lateral j)
    (small : 10 * firstOrder (along a e j) j 0 0 β μ < 21 * margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, window (along a e j s) (screen j) 3 0 sideways < 0 := by
  have cmp := ((launchLimit a e j 0 0 β μ).const_mul 10).eventually_lt
    ((firstRate a e hj).const_mul 21) small
  filter_upwards [cmp,measuredShares a e (tandemTip j) hj,self_mem_nhdsWithin] with s k sh pos
  have v : Stage1.FreelyEvolves Wave.tick (along a e j s) := by
    unfold along
    exact (initial a e (tandemTip j) s).free
  have u : Shares (-earlyTurn (along a e j s) j) (-halfScreen (along a e j s) (screen j) sideways 2) := by
    unfold along
    exact sh.1
  exact (thirdSign _ j β μ v u).2 (compare (show 0<s from pos) k)

end LightDeflection.Dynamic.Links.Collective
