import LightDeflection.Carry
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def halfRead (q : History) (n : ℕ) (i : CubicSite) (v : C19Neighbor → ℝ) :=
  ∑ d, v d * halfLink q n i d
def halfScreen (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  ∑ i ∈ D, halfRead q n i v

theorem echoSite {q : History} {j : CubicSite} {s : ℝ} {u : ℂ} {d : C19Neighbor}
    (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1) :
    halfRead q 2 (endSite j d) sideways =
      (skew d:ℝ) * (factor (c19Weight d) (gain*u)*through j d s) := by
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 _)
  rw [halfRead,Finset.sum_eq_single (c19Reverse d)]
  · have l : sideways (c19Reverse d) = (skew d:ℝ) := by
      unfold sideways skew; rw [c19_reverse_coord,c19_reverse_coord]; push_cast; ring
    rw [l,firstCarry t hb hd]
  · intro v _ hv
    by_cases ht : v = 14
    · rw [ht,show sideways 14 = 0 by norm_num [sideways,c19Coord],zero_mul]
    rw [halfLink,others t hd v hv ht,now.1]
    simp [dotR]
  · simp

private theorem combineEcho {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}
    (t : Starting q j s u) (hb : Bath (Stage2.history s)) (lit : gain*u ≠ 0)
    (hs : ∀ d ∈ outerThree, 0 < through j d s ∧ through j d s < through j (flipDir d) s) :
    halfScreen q (screen j) sideways 2 < 0 := by
  rw [halfScreen,screen,Finset.sum_image (endInjective j).injOn,pairSix]
  apply Finset.sum_neg
  · intro d hd
    obtain ⟨r,k⟩ := outerFacts hd
    rw [echoSite t hb r,echoSite t hb ((flipFacts d).1.trans r),(flipFacts d).2.1,k,keepWeight]
    push_cast
    have w : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
    have f : 0 < factor (c19Weight d) (gain*u) := by
      unfold factor
      have pos := Complex.normSq_pos.mpr lit
      positivity
    linarith only [mul_lt_mul_of_pos_left (hs d hd).2 f]
  · exact ⟨2,by decide⟩

set_option maxHeartbeats 1200000 in
theorem echoSign (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}
    (h : isolated A j) (hj : 2 ≤ lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, halfScreen (runHead a e A j s) (screen j) sideways 2 < 0 := by
  have p : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ d ∈ outerThree,
      0 < through j d s ∧ through j d s < through j (flipDir d) s := by
    rw [Filter.eventually_all_finset]
    exact fun d hd => throughOrder hj (outerFacts hd).1 (outerFacts hd).2
  filter_upwards [p,environment.filter_mono nhdsWithin_le_nhds] with s hs hb
  exact combineEcho (q:=packet a e A (depth j) s) (j:=j) (s:=s) (u:=(beam a e 1).chi j 0) (initial a e h s) hb.1 (litHead a e j) hs

end LightDeflection.Dynamic
