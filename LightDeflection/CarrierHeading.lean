import LightDeflection.CarrierPass
import LightDeflection.FiniteHeading
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Carrier
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (r : Run)

set_option maxHeartbeats 800000 in
theorem smoothFlow (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    DifferentiableAt ℝ (fun s => flow (lit r s) n i d) 0 := by
  have u (m : ℕ) (l : CubicSite) : DifferentiableAt ℝ (fun s => amp (lit r s) m l) 0 :=
    (packetSmooth r.a r.e r.A r.c m).1 l 0
  unfold flow flux dotR
  simp only [Complex.normSq_apply, Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  fun_prop

theorem smoothNet (N : ℕ) (t : ℤ) (w : Bond) :
    DifferentiableAt ℝ (fun s => net r s N t w) 0 := by
  unfold net plane
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro d _
  by_cases h : t ≤ depth i ∧ depth (nb i d) < t
  · simp only [h]
    apply DifferentiableAt.const_mul
    unfold across
    apply DifferentiableAt.fun_sum
    exact fun n _ => smoothFlow r n i d
  · simp only [h]
    exact differentiableAt_const _

theorem centered {b : ℤ} (sym : reflected b r.A = r.A) (N : ℕ) (t : ℤ) :
    net r 0 N t (offset b) = 0 := by
  have x (n) : lit r 0 n = viewed b (lit r 0 n) := by
    simpa only [lit,sym] using packetMirror r.a r.e r.A r.c (b:=b) (s:=0) (Or.inr rfl) n
  have eq (n) (i) : amp (lit r 0) n i = amp (lit r 0) n (mirror b i) :=
    congrArg (fun y : Q => y.chi i 0) (x n)
  have refl (i d) : across r 0 N i d = across r 0 N (mirror b i) (flipDir d) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [flow,flow,keepWeight,← mirroredNeighbor,← eq n i,← eq (n+1) i,← eq (n+2) i,
      ← eq n (nb i d),← eq (n+1) (nb i d),← eq (n+2) (nb i d)]
  let R := reach r.A (N+1)
  let D := R ∪ reflected b R
  have symD : reflected b D = D := by
    simp [D,reflected,Finset.image_union,Finset.image_image,Function.comp_def,twice,
      Finset.union_comm]
  have cover : R ⊆ D := Finset.subset_union_left
  have big : net r 0 N t (offset b) = plane D t (offset b) (across r 0 N) := by
    unfold net plane
    apply Finset.sum_subset cover
    intro i _ hi
    have z (d) : across r 0 N i d = 0 :=
      Finset.sum_eq_zero fun n hn => offFlow r 0 hi (Finset.mem_range.mp hn) d
    simp [z]
  rw [big]
  apply eq_zero_of_neg_eq
  conv_lhs => arg 1; arg 1; rw [← symD]
  rw [plane,plane,reflected,Finset.sum_image (Function.Involutive.injective (twice b)).injOn,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  rw [← mirroredNeighbor,sameDepth,sameDepth,offset,offset,← mirroredNeighbor,armFlip,armFlip,← refl i d]
  split <;> ring

def detector {b : ℤ} (sym : reflected b r.A = r.A) (N : ℕ) (t : ℤ) : Aperture.Reading where
  flux s := net r s N t mass
  moment s := net r s N t (offset b)
  rate := deriv (fun s => net r s N t (offset b)) 0
  powerLimit := Aperture.rightContinuous (Aperture.fromSmooth (smoothNet r N t mass))
  zero := centered r sym N t
  linear := Aperture.fromSmooth (smoothNet r N t (offset b))


/-- One fixed small positive strength works on both sides of the observed
cutoff reversal. No infinite-cutoff interchange is used. -/
theorem reversal {b : ℤ} (sym : reflected b r.A = r.A)
    (pos : ∀ N ∈ ({30,31} : Finset ℕ), ∀ t ∈ ({2,4} : Finset ℤ),
      0 < net r 0 N t mass)
    (a : (detector r sym 30 2).response (detector r sym 30 4) 2 < 0)
    (c : 0 < (detector r sym 31 2).response (detector r sym 31 4) 2) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      (detector r sym 30 2).secant (detector r sym 30 4) 2 s < 0 ∧
      0 < (detector r sym 31 2).secant (detector r sym 31 4) 2 s ∧
      (∀ N ∈ ({30,31} : Finset ℕ), ∀ t ∈ ({2,4} : Finset ℤ), 0 < net r s N t mass) := by
  have stable : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ N ∈ ({30,31} : Finset ℕ),
      ∀ t ∈ ({2,4} : Finset ℤ), 0 < net r s N t mass :=
    (eventually_all_finset _).mpr fun N hn => (eventually_all_finset _).mpr fun t ht =>
      (detector r sym N t).powerLimit.eventually_const_lt (pos N hn t ht)
  have d (N) (hn : N ∈ ({30,31} : Finset ℕ)) :=
    (detector r sym N 2).secantRate (detector r sym N 4) 2
      (pos N hn 2 (by simp)) (pos N hn 4 (by simp))
  filter_upwards [stable,(d 30 (by simp)).eventually_lt_const a,
    (d 31 (by simp)).eventually_const_lt c,self_mem_nhdsWithin] with s good x y hs
  have sp : 0 < s := hs
  have yp := (lt_div_iff₀ sp).mp y
  rw [zero_mul] at yp
  exact ⟨neg_of_div_neg_left x sp.le, yp, good⟩

end LightDeflection.Dynamic.Flyby.Carrier
