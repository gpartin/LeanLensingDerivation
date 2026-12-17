import LightDeflection.Moment
import LightDeflection.StraightPartner
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

theorem screenMoment (q : History) (j : CubicSite) (n : ℕ) :
    moment q (lateral j) (screen j) n =
    ∑ d ∈ six, (skew d:ℝ) * motion q n 0 (endSite j d) := by
  rw [moment,screen,Finset.sum_image (endInjective j).injOn]
  apply Finset.sum_congr rfl
  intro d _
  have a : arm (lateral j) (endSite j d) = (skew d:ℝ) := by
    rw [arm,endSite,lateralStep,leadSide]; push_cast; ring
  rw [a]

theorem silentEnd (t : Starting q j s u) (hb : Bath (Stage2.history s))
    {i : CubicSite} (hi : i ∈ screen j) : axial (q 1) i ∧ axial (q 2) i := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
  have h := (Finset.mem_filter.mp hd).2
  exact ⟨toAxial (t.now _ (by rw [endDepth j h]; omega)) (hb.axis 1 _),
    toAxial (endpointQuiet t hb h) (hb.axis 2 _)⟩

theorem storedSite (t : Starting q j s u) (hb : Bath (Stage2.history s))
    {d : C19Neighbor} (hd : rise d = 1) :
    motion q 2 0 (endSite j d) = 2 * (exitWork q j d + straightWork q j d) ∧
    (∑ n ∈ Finset.range 2, reading q n 0 (endSite j d) sideways) =
      (skew d:ℝ)*exitWork q j d := by
  have h := silentEnd t hb (i:=endSite j d)
    (Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,rfl⟩)
  have z : reading q 0 0 (endSite j d) sideways = 0 := by
    unfold reading
    apply Finset.sum_eq_zero
    intro v _
    have a := toAxial (t.now (nb (endSite j d) v)
      (by rw [stepDepth,endDepth j hd]; have := (bounds v).1; omega)) (hb.axis 1 _)
    rw [current,quiet (q:=q) (n:=0) a,quiet (q:=q) (n:=0) h.1]
    ring
  constructor
  · have pos := silentSite (n:=1) t.free h.1 h.2
    rw [pos]
    have r := readTwo t hb hd (fun _ => 1)
    simp only [reading,one_mul] at r
    rw [r]; rfl
  · have l : sideways (c19Reverse d) = (skew d:ℝ) := by
      unfold sideways skew; rw [c19_reverse_coord,c19_reverse_coord]; push_cast; ring
    rw [Finset.sum_range_succ,Finset.sum_range_one,z,zero_add,readTwo t hb hd,
      l,show sideways 14 = 0 by norm_num [sideways,c19Coord],zero_mul,add_zero]

set_option maxHeartbeats 1000000 in
theorem storedGap (t : Starting q j s u) (hb : Bath (Stage2.history s)) (lit : gain*u ≠ 0)
    (order : ∀ d ∈ outerThree, imbalance j d s < imbalance j (flipDir d) s) :
    moment q (lateral j) (screen j) 2 < 4 * window q (screen j) 2 0 sideways := by
  have eq : moment q (lateral j) (screen j) 2 - 4 * window q (screen j) 2 0 sideways =
      2 * ∑ d ∈ six, (skew d:ℝ)*(straightWork q j d - exitWork q j d) := by
    rw [screenMoment,window,Finset.sum_comm]
    simp only [screen,Finset.sum_image (endInjective j).injOn]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have p := storedSite t hb (Finset.mem_filter.mp hd).2
    rw [p.1,p.2]
    ring
  apply sub_neg.mp
  rw [eq]
  have g := gapSign t hb lit order
  exact mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2) g

end LightDeflection.Dynamic
