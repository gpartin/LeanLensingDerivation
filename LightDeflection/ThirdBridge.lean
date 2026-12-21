import LightDeflection.ReceiverPower
import LightDeflection.BridgeExchange
noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {s : ℝ} {j : CubicSite} {u : ℂ} {d : C19Neighbor}

private theorem scalePower (w : ℝ) (a p l m : ℂ) :
    Complex.normSq (gain*((w:ℂ)*(a*yc p l)+(w:ℂ)*a*yc p m)) =
      4/361 * factor w a * Complex.normSq (yc p l + yc p m) := by
  rw [show (w:ℂ)*(a*yc p l)+(w:ℂ)*a*yc p m = (w:ℂ)*a*(yc p l + yc p m) by ring,
    map_mul,map_mul,map_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,gainNorm,factor]
  ring

theorem received (t : Starting q j s u) (hb : Bath (Stage2.history s)) (r : rise d = 1) :
    cPower (q 3) (endSite j d) = 4/361 * factor (c19Weight d) (gain*u) * strength j d s := by
  have z := toAxial (t.now (endSite j d) (by rw [endDepth j r]; omega)) (hb.axis 1 _)
  have h := (twoKicks t hb r).1
  unfold dc at h
  rw [z.1,sub_zero] at h
  rw [cPower,h]
  exact scalePower _ _ _ _ _

def acrossTerm (q : History) (j : CubicSite) (d : C19Neighbor) :=
  duo j d 15 (exchange (q 3))

private theorem small {f x y b c : ℝ} (hf : 0 < f) (p : 0 < x-y) (k : x-y < 8*(b-c)) :
    0 < 4 * (4/361*f*x - 4/361*f*y) / 361 ∧
    1000 * (4 * (4/361*f*x - 4/361*f*y) / 361) < f*b-f*c := by
  have l := mul_pos hf p
  have r := mul_lt_mul_of_pos_left k hf
  constructor <;> linarith only [l,r]

attribute [local irreducible] strength through factor cPower directGap acrossTerm

theorem acrossSize (t : Starting q j s u) (hb : Bath (Stage2.history s)) (lit : gain*u ≠ 0)
    (hd : d ∈ outerThree)
    (p : 0 < strength j (flipDir d) s - strength j d s ∧
      strength j (flipDir d) s - strength j d s <
        8*(through j (flipDir d) s - through j d s)) :
    0 < acrossTerm q j d ∧ 1000 * acrossTerm q j d < directGap q j d := by
  have r := (outerFacts hd).1
  have k := (flipFacts d).1.trans r
  have hf : 0 < factor (c19Weight d) (gain*u) := by
    have w : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
    have v := Complex.normSq_pos.mpr lit
    unfold factor
    positivity
  rw [acrossTerm,bridge _ j hd,received t hb k,received t hb r,keepWeight,
    directGap,direct,direct,firstCarry t hb k,firstCarry t hb r,keepWeight]
  exact small hf p.1 p.2

def bridges (q : History) (j : CubicSite) :=
  ∑ d ∈ outerThree, acrossTerm q j d

theorem threeBridges (a : Launch) (e : ℝ) {A : Patch} (ha : isolated A j)
    (hj : 2 ≤ lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      let q := runHead a e A j s
      (∀ d ∈ outerThree, 0 < acrossTerm q j d ∧ 1000 * acrossTerm q j d < directGap q j d) ∧
      0 < bridges q j ∧ 1000 * bridges q j < -halfScreen q (screen j) sideways 2 := by
  have all : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ d ∈ outerThree,
      0 < strength j (flipDir d) s - strength j d s ∧
      strength j (flipDir d) s - strength j d s <
        8*(through j (flipDir d) s - through j d s) := by
    rw [Filter.eventually_all_finset]
    exact fun _ hd => powerOrder hj hd
  filter_upwards [all,environment.filter_mono nhdsWithin_le_nhds] with s hs env
  intro q
  have v (d) (hd : d ∈ outerThree) :=
    acrossSize (initial a e ha s) env.1 (litHead a e j) hd (hs d hd)
  have ne : outerThree.Nonempty := ⟨2,by decide⟩
  refine ⟨v,Finset.sum_pos (fun d hd => (v d hd).1) ne,?_⟩
  have eq : -halfScreen q (screen j) sideways 2 = ∑ d ∈ outerThree, directGap q j d :=
    (pairTotals a e ha env.1).2
  rw [eq,bridges,Finset.mul_sum]
  exact Finset.sum_lt_sum_of_nonempty ne fun d hd => (v d hd).2

end LightDeflection.Dynamic.Links
