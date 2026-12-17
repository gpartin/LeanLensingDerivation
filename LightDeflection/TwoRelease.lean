import LightDeflection.Transient
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable {q r : History} {j : CubicSite} {s : ℝ} {u : ℂ}

theorem identicalStorage (a : Starting q j s u) (b : Starting r j s u)
    (hb : Bath (Stage2.history s)) :
    moment q (lateral j) (screen j) 2 = moment r (lateral j) (screen j) 2 := by
  rw [screenMoment,screenMoment]
  apply Finset.sum_congr rfl
  intro d hd
  have h := (Finset.mem_filter.mp hd).2
  rw [(storedSite a hb h).1,(storedSite b hb h).1,exitExact a hb h,exitExact b hb h,
    straightWork,straightWork,otherExact a hb h,otherExact b hb h]

def Paired (q r : History) (j : CubicSite) : Prop :=
  earlyTurn q j = earlyTurn r j ∧ threshold q j = threshold r j ∧
  0 < -earlyTurn q j ∧ 3 * (-earlyTurn q j) < threshold q j ∧
  ∀ N, window q (screen j) (N+2) 0 sideways - window r (screen j) (N+2) 0 sideways =
    2 * (balanceMoment q (lateral j) (screen j) (N+2) -
      balanceMoment r (lateral j) (screen j) (N+2)) + after r j N - after q j N

set_option maxHeartbeats 1100000 in
theorem pairBudget (a : Starting q j s u) (b : Starting r j s u)
    (hb : Bath (Stage2.history s)) (lit : gain*u ≠ 0)
    (order : ∀ d ∈ outerThree, imbalance j d s < imbalance j (flipDir d) s)
    (neg : earlyTurn q j < 0) : Paired q r j := by
  have first : earlyTurn q j = earlyTurn r j := (equalPrefix a b hb).1 sideways
  have same : threshold q j = threshold r j := by
    rw [threshold,threshold,first,identicalStorage a b hb]
  have p := releaseGap (q:=q) (j:=j) (s:=s) (u:=u) a hb lit order neg
  refine ⟨first,same,p.1,p.2,fun N => ?_⟩
  rw [clearingLaw a hb N,clearingLaw b hb N,same]
  ring

def along (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) := runHead a e (tandem j) j s
def against (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) := oppositeRun a e (tandem j) j s

theorem reversedStart (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) :
    Starting (against a e j s) j s ((beam a e 1).chi j 0) := by
  have t := tipInput (backwards (depth j) (beam a e)) (tandemTip j) s
  rw [sameHead] at t
  exact t

set_option maxHeartbeats 1200000 in
theorem twoRelease (a : Launch) (e : ℝ) (hj : 2 ≤ lateral j) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Paired (along a e j t) (against a e j t) j := by
  have p : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d ∈ outerThree,
      imbalance j d t < imbalance j (flipDir d) t := by
    rw [Filter.eventually_all_finset]
    exact fun d hd => imbalanceOrder hj (outerFacts hd).1 (outerFacts hd).2
  filter_upwards [p,environment.filter_mono nhdsWithin_le_nhds,
    (inward a e (tandemTip j) hj).2.2] with t ho hb hn
  have neg := hn.2.1
  rw [monitor,transverseOnly] at neg
  exact pairBudget (q:=along a e j t) (r:=against a e j t) (s:=t) (j:=j)
    (u:=(beam a e 1).chi j 0) (initial a e (tandemTip j) t)
    (reversedStart a e j t) hb.1 (litHead a e j) ho neg

end LightDeflection.Dynamic
