import LightDeflection.Turn
import LightDeflection.Plane
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}

def advancing := Finset.univ.filter (fun d : C19Neighbor => 0 < rise d)
def emitted (q : History) (j : CubicSite) (axis : C19Neighbor → ℤ) :=
  ∑ d ∈ advancing, (axis d:ℝ)*exitWork q j d

theorem advancingSplit : advancing = insert 17 six ∧ (17 : C19Neighbor) ∉ six := by decide

theorem sameLateral (h : isolated A j) {s : ℝ} (hb : Bath (Stage2.history s)) :
    emitted (runHead a e A j s) j skew = monitor a e A j sideways s := by
  rw [emitted,advancingSplit.1,Finset.sum_insert advancingSplit.2,
    show skew 17 = 0 by rfl,Int.cast_zero,zero_mul,zero_add,monitorSum]
  apply Finset.sum_congr rfl
  intro d hd
  have hr := (Finset.mem_filter.mp hd).2
  rw [(sensor a e h hb hr).1,runHead,exitExact (initial a e h s) hb hr]
  rfl

private theorem straightPositive {q : History} (j : CubicSite)
    (n : ∀ v : C19Neighbor, v ≠ 14 → current q 1 0 (lead (lead j)) v = 0)
    (lit : 0 < reading q 1 0 (lead (lead j)) forward) :
    0 < exitWork q j 17 := by
  rw [reading,Finset.sum_eq_single (14:C19Neighbor)] at lit
  · rw [show forward 14 = 2 by norm_num [forward,c19Coord]] at lit
    change 0 < current q 1 0 (lead (lead j)) 14
    linarith
  · intro v _ hv; rw [n v hv,mul_zero]
  · simp

private def tips (A : Patch) (j : CubicSite) (q : History) : Prop :=
  ∀ (n : ℕ) (i : CubicSite), depth i = depth j+2*((n:ℤ)+1) → (back^[n+1]) i ∈ A →
    reading q n 0 i sideways = 0 ∧ reading q n 0 i forward = motion q (n+1) 0 i ∧
    0 < reading q n 0 i forward

private theorem straight {q : History} (h : isolated A j) (hs : tips A j q)
    (cone : ∀ (n : ℕ) (i : CubicSite), depth j+2*(n:ℤ) < depth i → axial (q (n+1)) i) :
    0 < exitWork q j 17 := by
  let i := lead (lead j)
  have hi : depth i = depth j+2*((1:ℤ)+1) := by unfold i; rw [leadDepth,leadDepth]; omega
  have hit : (back^[1+1]) i ∈ A := by
    have eq (l) : back (lead l) = l := reverseSite _ 17
    change back (back (lead (lead j))) ∈ A
    rw [eq,eq]
    exact h.1
  refine straightPositive (q:=q) j ?_ (hs 1 i hi hit).2.2
  intro v hv
  have r := cone 1 i (by omega)
  have m := cone 1 (nb i v) (by
    rw [stepDepth]; have := (bounds v).2.2 hv; omega)
  change current q 1 0 i v = 0
  rw [current,quiet (q:=q) (n:=1) m,quiet (q:=q) (n:=1) r]
  ring

private theorem forwardTotal (q : History) (j : CubicSite)
    (center : 0 < exitWork q j 17)
    (pairs : ∀ d ∈ outerThree, 0 < exitWork q j d ∧ exitWork q j d < exitWork q j (flipDir d)) :
    0 < emitted q j rise := by
  rw [emitted,advancingSplit.1,Finset.sum_insert advancingSplit.2,show rise 17 = 2 by rfl,pairSix]
  apply add_pos_of_pos_of_nonneg (mul_pos (by norm_num) center)
  apply Finset.sum_nonneg
  intro d hd
  have r := (outerFacts hd).1
  rw [(flipFacts d).1,r,Int.cast_one,one_mul,one_mul]
  exact (add_pos (pairs d hd).1 ((pairs d hd).1.trans (pairs d hd).2)).le

private theorem combine {q : History} {t : ℝ} (h : isolated A j) (entry : tips A j q)
    (cone : ∀ (n : ℕ) (i : CubicSite), depth j+2*(n:ℤ) < depth i → axial (q (n+1)) i)
    (pairs : ∀ d ∈ outerThree, 0 < exitWork q j d ∧ exitWork q j d < exitWork q j (flipDir d))
    (eq : emitted q j skew = t) (neg : t < 0) :
    reading q 0 0 (lead j) sideways = 0 ∧ 0 < reading q 0 0 (lead j) forward ∧
    0 < emitted q j rise ∧ emitted q j skew < 0 ∧ emitted q j skew = t := by
  have hit : (back^[0+1]) (lead j) ∈ A := by
    change back (lead j) ∈ A
    rw [show back (lead j) = j from reverseSite j 17]
    exact h.1
  have r := entry 0 (lead j) (by rw [leadDepth]; omega) hit
  exact ⟨r.1,r.2.2,forwardTotal q j (straight h entry cone) pairs,eq.trans_lt neg,eq⟩

set_option maxHeartbeats 900000 in
/-- At the same site that just registered a straight first arrival,
the next update sends net inward transverse work across its seven
forward bonds, with the double-depth link retained. -/
theorem behindTip (h : isolated A j) (hj : 2 ≤ lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      let q := runHead a e A j s
      reading q 0 0 (lead j) sideways = 0 ∧ 0 < reading q 0 0 (lead j) forward ∧
      0 < emitted q j rise ∧ emitted q j skew < 0 ∧
      emitted q j skew = monitor a e A j sideways s := by
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds,
    (firstDirection a e A (depth j)).filter_mono nhdsWithin_le_nhds,
    allPairs a e h hj,
    (inward a e h hj).2.2] with s hb entry pairs sign
  exact combine (q:=runHead a e A j s) h entry (packetCone a e A (depth j) hb.1)
    pairs (sameLateral a e h hb.1) sign.2.1

end LightDeflection.Dynamic
