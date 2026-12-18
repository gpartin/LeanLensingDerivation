import LightDeflection.GateStorage
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (n : ℕ)

def crestSq := Complex.normSq (launchField j s (n+1) (nose j n))

theorem crestOld {i : CubicSite} (hi : tipCut j n ≤ depth i) (hn : 0 < n) :
    launchField j s n i = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have off : i ∉ reach (tandem j) m := by
      intro h
      have := narrow j h
      have := abs_nonneg (lateral i - lateral j)
      unfold tipCut at hi
      omega
    exact (Carrier.silent (setup j) s (N:=m) off m le_rfl).2

theorem crestOnly {i : CubicSite} (hi : tipCut j n ≤ depth i) (ne : i ≠ nose j n) :
    launchField j s (n+1) i = 0 :=
  (Carrier.silent (setup j) s (N:=n) (i:=i)
    (fun a => ne (outermost j n a hi)) n le_rfl).2

theorem crestAt : nose j n ∈ cloud j n :=
  reachMono _ (Nat.le_succ n) (reached j n)

theorem crestSqBound (bath : Bath (Stage2.history s)) :
    crestSq j s n ≤ (1/400:ℝ)^n := by
  have p := (spot exampleLaunch (Real.pi/3) (tandem j) (depth j) bath n (nose j n)
    (atDepth j n) (by rw [findSeed]; exact (tandemTip j).1)).2
  have e : ‖launchField j s (n+1) (nose j n)‖ ≤ (1/20:ℝ)^n := by
    have h := le_trans (le_add_of_nonneg_right (norm_nonneg _)) p
    rw [show exampleLaunch.amp = 1 by rfl,abs_one,mul_one] at h
    exact h
  rw [crestSq,Complex.normSq_eq_norm_sq,show (1/400:ℝ) = (1/20:ℝ)^2 by norm_num,← pow_mul,
    mul_comm 2 n,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) e _

theorem crestSum (w : CubicSite → ℝ) :
    (∑ i ∈ cloud j n, if tipCut j n ≤ depth i then
      w i * Complex.normSq (launchField j s (n+1) i) else 0) =
    w (nose j n) * crestSq j s n := by
  rw [Finset.sum_eq_single_of_mem _ (crestAt j n)]
  · rw [ite_eq_left (show tipCut j n ≤ depth (nose j n) by rw [atDepth]; exact le_rfl)]
    rfl
  · intro i _ ne
    split
    next h => rw [crestOnly j s n h ne,map_zero,mul_zero]
    · rfl

theorem forwardWeight :
    (∑ d : C19Neighbor, if tipCut j n ≤ depth (nb (nose j n) d) then
      c19Weight d / 4 else 0) = 15/4 := by
  have g (d) : tipCut j n ≤ depth (nb (nose j n) d) ↔ 0 ≤ rise d := by
    rw [tipCut,stepDepth,atDepth,← rise]; omega
  simp only [g]
  norm_num [rise,c19Coord,c19Weight,C19Neighbor,Fin.sum_univ_succ]

def innerEnd : Bond := fun i d =>
  if tipCut j n ≤ depth i ∧ tipCut j n ≤ depth (nb i d) then
    c19Weight d / 4 * Complex.normSq (launchField j s (n+1) i) else 0

theorem endSum : (∑ i ∈ cloud j n, ∑ d, innerEnd j s n i d) =
    15/4 * crestSq j s n := by
  let w := fun i => ∑ d : C19Neighbor, if tipCut j n ≤ depth (nb i d) then
    c19Weight d / 4 else 0
  have eq : w (nose j n) = 15/4 := forwardWeight j n
  rw [← eq,← crestSum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : tipCut j n ≤ depth i
  · simp only [w,hi,ite_true,innerEnd,true_and,Finset.sum_mul,ite_mul,zero_mul]
  · simp [innerEnd,hi]

theorem endSwap : (∑ i ∈ cloud j n, ∑ d, innerEnd j s n (nb i d) (c19Reverse d)) =
    15/4 * crestSq j s n := by
  rw [← endSum]
  symm
  apply reverseWhole
  · intro i d h
    have off : i ∉ reach (tandem j) n := by
      intro hi
      exact h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨_,hi,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩))
    have v := (Carrier.silent (setup j) s (N:=n) off n le_rfl).2
    simp [innerEnd,launchField,v]
  · intro i d h
    have v := (Carrier.silent (setup j) s (N:=n) (i:=i) (smaller h) n le_rfl).2
    simp [innerEnd,launchField,v]

theorem splitTipLink (hn : 0 < n) (i : CubicSite) (d : C19Neighbor) :
    (if tipCut j n ≤ depth i then storedLink (lit (setup j) s) n i d else 0) =
    (if tipCut j n ≤ depth i ∧ depth (nb i d) < tipCut j n then
      storedLink (lit (setup j) s) n i d else 0) +
      innerEnd j s n i d + innerEnd j s n (nb i d) (c19Reverse d) := by
  by_cases hi : tipCut j n ≤ depth i
  · by_cases hk : tipCut j n ≤ depth (nb i d)
    · have u : Carrier.amp (lit (setup j) s) n i = 0 := crestOld j s n hi hn
      have v : Carrier.amp (lit (setup j) s) n (nb i d) = 0 := crestOld j s n hk hn
      simp [innerEnd,storedLink,Carrier.linkEnergy,reverseSite,weightBack,hi,hk,not_lt.mpr hk,
        u,v,launchField,Complex.normSq_neg]
      ring
    · simp [innerEnd,reverseSite,hi,hk,lt_of_not_ge hk]
  · simp [innerEnd,reverseSite,hi]

theorem tipDecomposition (hn : 0 < n) :
    frontEnergy j s (tipCut j n) n = gateCost j s n (tipCut j n) + 176 * crestSq j s n := by
  have e := crestSum j s n (fun _ => 337/2)
  have step (i : CubicSite) :
      (if tipCut j n ≤ depth i then Carrier.energy (lit (setup j) s) n i else 0) =
      (if tipCut j n ≤ depth i then 337/2 * Complex.normSq (launchField j s (n+1) i) else 0) +
      ∑ d, if tipCut j n ≤ depth i then storedLink (lit (setup j) s) n i d else 0 := by
    by_cases h : tipCut j n ≤ depth i
    · have u : Carrier.amp (lit (setup j) s) n i = 0 := crestOld j s n h hn
      simp only [h,ite_true,Carrier.energy,u,sub_zero,launchField,storedLink]
    · simp [h]
  change (∑ i ∈ downstream (cloud j n) (tipCut j n), Carrier.energy (lit (setup j) s) n i) = _
  rw [downstream,Finset.sum_filter]
  simp_rw [step,splitTipLink j s n hn,Finset.sum_add_distrib]
  rw [e,endSum,endSwap,gateCost]
  ring

theorem threeSquares (x y z : ℂ) :
    Complex.normSq (x+y+z) ≤ 9 * ((Complex.normSq x + Complex.normSq y)/4 + Complex.normSq z) := by
  have a := Complex.normSq_nonneg (x-y)
  have b := Complex.normSq_nonneg (x-4*z)
  have c := Complex.normSq_nonneg (y-4*z)
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at *
  linarith only [a,b,c]

theorem neighborToll {q : History} {i : CubicSite} {n : ℕ}
    (z : Carrier.amp q n i = 0) (d : C19Neighbor) :
    c19Weight d * Complex.normSq (Carrier.amp q (n+1) i) ≤
      9 * Carrier.energy q n (nb i d) := by
  let k := nb i d
  let x := Carrier.amp q (n+1) i
  let y := Carrier.amp q n k
  let v := Carrier.amp q (n+1) k
  have h := threeSquares (x-y) v (y-v)
  rw [show x-y+v+(y-v) = x by ring,← Complex.normSq_neg (x-y),neg_sub,
    ← Complex.normSq_neg (y-v),neg_sub] at h
  have a := mul_le_mul_of_nonneg_left h (wPos d).le
  have w : c19Weight d ≤ 337/2 := by unfold c19Weight; split <;> norm_num
  have c := mul_le_mul_of_nonneg_right w (Complex.normSq_nonneg (v-y))
  have b := Finset.single_le_sum (f:=storedLink q n k)
    (fun e _ => storedNonneg _ _ _ e) (Finset.mem_univ (c19Reverse d))
  rw [show storedLink q n k (c19Reverse d) = _ from storedReverse q n i d,storedLink,
    Carrier.linkEnergy,z,sub_zero] at b
  change c19Weight d * ((Complex.normSq (y-x) + Complex.normSq v)/4) ≤ _ at b
  change c19Weight d * Complex.normSq x ≤ 9 *
    (337/2 * Complex.normSq (v-y) + ∑ e, storedLink q n k e)
  linarith only [a,b,c]

def behindDirs := Finset.univ.filter fun d : C19Neighbor => rise d < 0

theorem behindWeight : ∑ d ∈ behindDirs, c19Weight d = 9 := by
  norm_num [behindDirs,Finset.sum_filter,c19Weight,C19Neighbor,Fin.sum_univ_succ,rise,c19Coord]


theorem costBehind (hn : 0 < n) :
    crestSq j s n ≤ stripEnergy j s n (tipCut j n - 2) (tipCut j n) := by
  let i := nose j n
  let q := lit (setup j) s
  have h : Carrier.amp q n i = 0 := crestOld j s n (i:=i) (atDepth j n).ge hn
  have point := Finset.sum_le_sum (s:=behindDirs) fun d _ => neighborToll h d
  rw [← Finset.sum_mul,behindWeight,← Finset.mul_sum] at point
  have cover : behindDirs.image (nb i) ⊆ strip (cloud j n) (tipCut j n-2) (tipCut j n) := by
    intro l hl
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hl
    have p := (Finset.mem_filter.mp hd).2
    have hi : i ∈ reach (tandem j) n := reached j n
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_,hi,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩),?_⟩
    have r : -2 ≤ rise d := (LightDeflection.Dynamic.bounds d).1
    rw [stepDepth,← rise,show depth i = tipCut j n from atDepth j n]
    omega
  have e := Finset.sum_le_sum_of_subset_of_nonneg (f:=Carrier.energy q n) cover
    (fun k _ _ => Carrier.positive ..)
  have inj : Function.Injective (nb i) := fun d e h => uniqueOffset i d e h
  rw [Finset.sum_image inj.injOn] at e
  exact (le_of_mul_le_mul_left point (by norm_num : (0:ℝ) < 9)).trans e

end LightDeflection.Dynamic.Flyby.Modes
