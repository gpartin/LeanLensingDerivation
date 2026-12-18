import LightDeflection.ForwardAperture
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Aperture
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Finite measurements. No interchange of the cutoff and strength limits. -/
structure Reading where
  flux : ℝ → ℝ
  moment : ℝ → ℝ
  rate : ℝ
  powerLimit : Tendsto flux (𝓝[>] 0) (𝓝 (flux 0))
  zero : moment 0 = 0
  linear : Right moment rate

variable (r : Run) {b : ℤ} (t : ℤ) (N : ℕ)

def net (symm : reflected b r.A = r.A) : Reading where
  flux s := scan r t mass s N
  moment s := scan r t (offset b) s N
  rate := deriv (fun s => scan r t (offset b) s N) 0
  powerLimit := rightContinuous (fromSmooth (smoothScan r t mass N))
  zero := momentZero r symm t N
  linear := fromSmooth (smoothScan r t (offset b) N)

def forwardOnly (symm : reflected b r.A = r.A) : Reading where
  flux s := direction r plus t mass s N
  moment s := direction r plus t (offset b) s N
  rate := forwardRate r t (offset b) N
  powerLimit := rightContinuous (forwardRight r t mass N)
  zero := directionZero r plus symm t N
  linear := forwardRight r t (offset b) N

namespace Reading
variable (x y : Reading) (H : ℝ)

def centerAt (s : ℝ) := x.moment s / x.flux s
def gain := x.rate / x.flux 0
def secant (s : ℝ) := (y.centerAt s - x.centerAt s)/H
def response := (y.gain-x.gain)/H

theorem centerRate (positive : 0 < x.flux 0) :
    Tendsto (fun s => x.centerAt s / s) (𝓝[>] 0) (𝓝 x.gain) := by
  have p := x.linear
  simp only [Right,x.zero,sub_zero] at p
  exact (p.div x.powerLimit positive.ne').congr fun _ => div_right_comm _ _ _

theorem secantRate (a : 0 < x.flux 0) (b : 0 < y.flux 0) :
    Tendsto (fun s => x.secant y H s / s) (𝓝[>] 0) (𝓝 (x.response y H)) := by
  apply (((y.centerRate b).sub (x.centerRate a)).div_const H).congr
  intro s
  simp only [secant,← sub_div,div_right_comm (y.centerAt s-x.centerAt s) s H]

theorem inward (a : 0 < x.flux 0) (b : 0 < y.flux 0) (h : 0 < H)
    (k : y.rate*x.flux 0 < x.rate*y.flux 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < x.flux s ∧ 0 < y.flux s ∧ x.secant y H s < 0 := by
  have neg : x.response y H < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr ((div_lt_div_iff₀ b a).mpr k)) h
  filter_upwards [x.powerLimit.eventually_const_lt a,y.powerLimit.eventually_const_lt b,
    (x.secantRate y H a b).eventually (gt_mem_nhds neg),self_mem_nhdsWithin] with s u v w p
  exact ⟨u,v,neg_of_div_neg_left w (show 0≤s from le_of_lt p)⟩

theorem outward (a : 0 < x.flux 0) (b : 0 < y.flux 0) (h : 0 < H)
    (k : x.rate*y.flux 0 < y.rate*x.flux 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < x.flux s ∧ 0 < y.flux s ∧ 0 < x.secant y H s := by
  have pos : 0 < x.response y H :=
    div_pos (sub_pos.mpr ((div_lt_div_iff₀ a b).mpr k)) h
  filter_upwards [x.powerLimit.eventually_const_lt a,y.powerLimit.eventually_const_lt b,
    (x.secantRate y H a b).eventually (lt_mem_nhds pos),self_mem_nhdsWithin] with s u v w p
  have q := (lt_div_iff₀ (show 0<s from p)).mp w
  rw [zero_mul] at q
  exact ⟨u,v,q⟩

end Reading
end LightDeflection.Dynamic.Flyby.Aperture
