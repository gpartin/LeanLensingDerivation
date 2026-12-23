import LightDeflection.Polar
import LightDeflection.Stored
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

theorem polarQuiet {x y : Q} {i : CubicSite} (a : axial x i) (b : axial y i) :
    polarization x y i = 0 := by
  simp [polarization,linkPair,dotR,pullC,pullP,adj_formula,axialArea a,a.1,b.1,b.2.2.1]

theorem initialBalance (t : Starting q j s u) (hb : Bath (Stage2.history s)) :
    2 * balanceMoment q (lateral j) (screen j) 2 = moment q (lateral j) (screen j) 2 := by
  have site (i) (hi : i ∈ screen j) :
      motion q 2 0 i = 2 * polarization (q 2) (q 3) i := by
    obtain ⟨a,b⟩ := silentEnd t hb hi
    have eq := ledger t.free 1 0 i
    have z : motion q 1 0 i = 0 := by simp [motion,kinetic,a.1,a.2.2.1,b.1,b.2.2.1]
    rw [z,sub_zero,polarWork,polarQuiet b a,sub_zero] at eq
    linarith only [eq,silentSite (n:=1) t.free a b]
  rw [balanceMoment,moment,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [site i hi]
  ring

def earlyTurn (q : History) (j : CubicSite) := window q (screen j) 2 0 sideways
def threshold (q : History) (j : CubicSite) :=
  earlyTurn q j - moment q (lateral j) (screen j) 2

private theorem threeTimes {m t : ℝ} (h : m < 4*t) (n : t < 0) :
    0 < -t ∧ 3 * (-t) < t-m := ⟨neg_pos.mpr n,by linarith only [h]⟩

set_option maxHeartbeats 900000 in
theorem releaseGap (t : Starting q j s u) (hb : Bath (Stage2.history s)) (lit : gain*u ≠ 0)
    (order : ∀ d ∈ outerThree, imbalance j d s < imbalance j (flipDir d) s)
    (neg : earlyTurn q j < 0) :
    0 < -earlyTurn q j ∧ 3 * (-earlyTurn q j) < threshold q j := by
  exact threeTimes (m:=moment q (lateral j) (screen j) 2) (t:=earlyTurn q j)
    (storedGap (q:=q) (j:=j) (s:=s) (u:=u) t hb lit order) neg

def after (q : History) (j : CubicSite) (N : ℕ) :=
  ∑ n ∈ Finset.range N, crossingCost q (lateral j) (screen j) (n+2)

theorem clearingLaw (t : Starting q j s u) (hb : Bath (Stage2.history s)) (N : ℕ) :
    window q (screen j) (N+2) 0 sideways =
      threshold q j + 2 * balanceMoment q (lateral j) (screen j) (N+2) - after q j N := by
  have p := polarWindow t.free (lateral j) (screen j) (N+2)
  rw [show Finset.range (N+2) = Finset.range (2+N) by rw [Nat.add_comm],
      Finset.sum_range_add] at p
  simp_rw [show ∀ n : ℕ, 2+n=n+2 from fun n => Nat.add_comm 2 n] at p
  unfold threshold earlyTurn after
  linarith only [p,polarWindow t.free (lateral j) (screen j) 2,initialBalance t hb]

end LightDeflection.Dynamic
