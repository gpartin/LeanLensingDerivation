import LightDeflection.MirrorNorm
import LightDeflection.ScreenForm
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def pullRows (q : History) (j : CubicSite) (n : ℕ) (β : ℝ) :=
  loads (screen j) (q (n+3)) β

def moves (q : History) (n : ℕ) (α β μ : ℝ) :=
  motionRows (q (n+2)) (q (n+3)) α β μ

def cap (q : History) (j : CubicSite) (n : ℕ) (α β μ : ℝ) :=
  envelope (expand (screen j)) (pullRows q j n β) (moves q n α β μ)
    (pullRows (Screen.swap j q) j n β) (moves (Screen.swap j q) n α β μ)

variable (q : History) (j : CubicSite) (n : ℕ) (α β μ : ℝ)

theorem jointBound :
    |impulseAt q j n + mixedAt q j n + 2*α*directAt q j n| ≤ cap q j n α β μ := by
  rw [← pooled q j n α β μ]
  exact reflectedBound _ _ _ _ _ (jointFlip (q (n+2)) (q (n+3)) j α β μ)

theorem zeroCap (eq : Screen.swap j q = q) : cap q j n α β μ = 0 := by
  rw [cap,eq,envelope,sub_self,sub_self]
  simp [size,squared]

attribute [local irreducible] earlyTurn directAt mixedAt impulseAt bridges other cap window screen

theorem remaining :
    -cap q j 0 0 β μ - bridges q j ≤ other q j ∧
      other q j ≤ cap q j 0 0 β μ - bridges q j := by
  have k := jointBound q j 0 0 β μ
  rw [mul_zero,zero_mul,add_zero,abs_le] at k
  rw [other]
  exact ⟨sub_le_sub k.1 le_rfl,sub_le_sub k.2 le_rfl⟩

def center (q : History) (j : CubicSite) (n : ℕ) (α : ℝ) :=
  2*(1-α)*directAt q j n

private theorem shift (d m h a : ℝ) :
    (2*h+d+m) - 2*(1-a)*h = d+m+2*a*h := by ring

theorem centeredBound (h : Stage1.FreelyEvolves Wave.tick q) :
    |Screen.late q j n - center q j n α| ≤ cap q j n α β μ := by
  rw [readingStep h,center,shift]
  exact jointBound _ _ _ _ _ _

private theorem decideSign {x y z b : ℝ}
    (up : |z-2*y| ≤ b) (size : Shares (-x) (-y)) :
    (10*b ≤ 11*(-x) → z < 0) ∧ (10*b ≤ 21*(-x) → x+z < 0) := by
  have hi := (abs_le.mp up).2
  constructor <;> intro k <;> linarith only [hi,k,size.1]

theorem thirdSign (h : Stage1.FreelyEvolves Wave.tick q)
    (sh : Shares (-earlyTurn q j) (-halfScreen q (screen j) sideways 2)) :
    (10*cap q j 0 0 β μ ≤ 11*(-earlyTurn q j) → Screen.late q j 0 < 0) ∧
    (10*cap q j 0 0 β μ ≤ 21*(-earlyTurn q j) →
      window q (screen j) 3 0 sideways < 0) := by
  have k := centeredBound q j 0 0 β μ h
  rw [center,sub_zero,mul_one,directAt,zero_add] at k
  have w := Screen.through q j 1
  rw [Finset.sum_range_one] at w
  have w3 : window q (screen j) 3 0 sideways = _ := w
  rw [w3]
  exact decideSign k sh

end LightDeflection.Dynamic.Links.Collective
