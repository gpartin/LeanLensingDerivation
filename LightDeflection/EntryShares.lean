import LightDeflection.LinkShares

noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {j : CubicSite} {d : C19Neighbor} {s : ℝ} {u : ℂ}

def inwardGap (q : History) (j : CubicSite) (d : C19Neighbor) :=
  exitWork q j (flipDir d) - exitWork q j d

def direct (q : History) (j : CubicSite) (d : C19Neighbor) :=
  halfLink q 2 (endSite j d) (c19Reverse d)

def coupled (q : History) (j : CubicSite) (d : C19Neighbor) :=
  mixedLink q 1 (endSite j d) (c19Reverse d)

def directGap (q : History) (j : CubicSite) (d : C19Neighbor) :=
  direct q j (flipDir d) - direct q j d

theorem entrySplit (t : Starting q j s u) (h : Bath (Stage2.history s)) (r : rise d = 1) :
    exitWork q j d = direct q j d + coupled q j d := by
  have p := toAxial (t.now (endSite j d) (by rw [endDepth j r]; omega)) (h.axis 1 _)
  have v := toAxial (endpointQuiet t h r) (h.axis 2 _)
  have z : halfLink q 1 (endSite j d) (c19Reverse d) = 0 := by
    rw [halfLink,p.1,show 1+1 = 2 by rfl,v.1]
    simp [dotR]
  rw [exitWork,splitLink,z,zero_add]
  rfl

theorem linkComponents (t : Starting q j s u) (h : Bath (Stage2.history s)) (hd : d ∈ outerThree)
    (lit : gain*u ≠ 0)
    (shares : Shares (via j (flipDir d) s - via j d s) (through j (flipDir d) s - through j d s)) :
    Shares (inwardGap q j d) (directGap q j d) ∧
    5 * inwardGap q j d < 100 * (coupled q j (flipDir d) - coupled q j d) ∧
    100 * (coupled q j (flipDir d) - coupled q j d) < 45 * inwardGap q j d := by
  have r := (outerFacts hd).1
  have k := (flipFacts d).1.trans r
  have pos : 0 < factor (c19Weight d) (gain*u) := by
    have w : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
    unfold factor
    have v := Complex.normSq_pos.mpr lit
    positivity
  have v : Shares (inwardGap q j d) (directGap q j d) := by
    rw [inwardGap,directGap,direct,direct,exitExact t h k,exitExact t h r,
      firstCarry t h k,firstCarry t h r,keepWeight,← mul_sub,← mul_sub]
    exact scaleShares shares pos
  have m : coupled q j (flipDir d) - coupled q j d = inwardGap q j d - directGap q j d := by
    rw [inwardGap,directGap,entrySplit t h k,entrySplit t h r]
    ring
  rw [m]
  exact ⟨v,(sharesBounds v).2.2⟩

theorem pairTotals (a : Launch) (e : ℝ) {A : Patch} (ha : isolated A j)
    (h : Bath (Stage2.history s)) :
    let p := runHead a e A j s;
    -earlyTurn p j = ∑ d ∈ outerThree, inwardGap p j d ∧
    -halfScreen p (screen j) sideways 2 = ∑ d ∈ outerThree, directGap p j d := by
  intro p
  have t : Starting p j s ((beam a e 1).chi j 0) := initial a e ha s
  have eq : earlyTurn p j = monitor a e A j sideways s :=
    (transverseOnly a e A (depth j) s (screen j) 2 sideways).symm
  constructor
  · rw [eq,monitorSum,pairSix,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨r,o⟩ := outerFacts hv
    have k := (flipFacts v).1.trans r
    rw [(sensor a e ha h r).1,(sensor a e ha h k).1,(flipFacts v).2.1,o,
      inwardGap,exitExact t h k,exitExact t h r]
    simp only [headAmp]
    push_cast
    ring
  · rw [halfScreen,screen,Finset.sum_image (endInjective j).injOn,pairSix,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨r,o⟩ := outerFacts hv
    have k := (flipFacts v).1.trans r
    rw [echoSite t h r,echoSite t h k,(flipFacts v).2.1,o,directGap,direct,direct,
      firstCarry t h k,firstCarry t h r]
    push_cast
    ring

theorem measuredShares (a : Launch) (e : ℝ) {A : Patch} (ha : isolated A j) (hj : 2 ≤ lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      let p := runHead a e A j s
      Shares (-earlyTurn p j) (-halfScreen p (screen j) sideways 2) ∧
      ∀ d ∈ outerThree, Shares (inwardGap p j d) (directGap p j d) ∧
        5 * inwardGap p j d < 100 * (coupled p j (flipDir d) - coupled p j d) ∧
        100 * (coupled p j (flipDir d) - coupled p j d) < 45 * inwardGap p j d := by
  have all : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ v ∈ outerThree,
      Shares (via j (flipDir v) s - via j v s) (through j (flipDir v) s - through j v s) := by
    rw [Filter.eventually_all_finset]
    exact fun _ hv => pairShare hj hv
  filter_upwards [all,environment.filter_mono nhdsWithin_le_nhds] with s h hs
  intro p
  have v (d) (hd : d ∈ outerThree) :=
    linkComponents (initial a e ha s) hs.1 hd (litHead a e j) (h d hd)
  refine ⟨?_,v⟩
  obtain ⟨x,y⟩ := pairTotals a e ha hs.1
  rw [show -earlyTurn p j = _ from x,show -halfScreen p (screen j) sideways 2 = _ from y]
  exact sumShares outerThree ⟨2,by decide⟩ _ _ (fun d hd => (v d hd).1)

end LightDeflection.Dynamic.Links
