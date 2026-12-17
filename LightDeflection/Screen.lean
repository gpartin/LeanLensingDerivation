import LightDeflection.Fan
import LightDeflection.Gate
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ} {d : C19Neighbor}

theorem fromLead (q : History) (j : CubicSite) (d : C19Neighbor) :
    exitWork q j d = -current q 1 0 (lead j) d := reverseCurrent _ _ _ _ _

theorem otherExact (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1) :
    current q 1 0 (endSite j d) 14 =
    factor (c19Weight d) (gain*u)*response2 (endSite j d) (nb j d) (lead j) s := by
  let i := endSite j d
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 i)
  have m : nb i 14 = nb j d := backStep j d
  have am := atNeighbor t d (by omega : 0 < rise d)
  have hl : depth j < depth (nb j d) := by rw [stepDepth,← rise,hd]; omega
  obtain ⟨ac,ap⟩ := pullLaw t hb hd (nb j d) hl
  obtain ⟨c,p⟩ := twoKicks t hb hd
  change current q 1 0 i 14 = _
  rw [current,show c19Weight 14 = 1 by norm_num [c19Weight],one_mul,m,
    quiet (q:=q) (n:=1) now,sub_zero,feed,ac,ap,am,c,p]
  have swap (x y : ℂ) : dotR ((c19Weight d:ℂ)*(gain*u)*x)
      (gain*((c19Weight d:ℂ)*(gain*u*y)+(c19Weight d:ℂ)*(gain*u)*x)) =
      c19Weight d * dotR ((gain*u)*x)
      (gain*((c19Weight d:ℂ)*(gain*u*x)+(c19Weight d:ℂ)*(gain*u)*y)) := by
    rw [mul_assoc,
      mul_assoc (c19Weight d:ℂ) (gain*u) y,add_comm ((c19Weight d:ℂ)*(gain*u*y))]
    generalize (gain*u*x) = X
    generalize (gain*((c19Weight d:ℂ)*X+(c19Weight d:ℂ)*(gain*u*y))) = Y
    simp [dotR,Complex.mul_re,Complex.mul_im]
    ring
  rw [swap,swap,← mul_add]
  exact linkWork _ _ _ _ _ _

theorem noThird (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1)
    (v : C19Neighbor) (h : v ≠ c19Reverse d) (h' : v ≠ 14) :
    current q 1 0 (endSite j d) v = 0 := by
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 _)
  have hl : depth j < depth (nb (endSite j d) v) := by
    rw [stepDepth,endDepth j hd]; have := (bounds v).1; omega
  obtain ⟨ac,ap⟩ := pullLaw t hb hd _ hl
  rw [current,quiet (q:=q) (n:=1) now,feed,ac,ap,others t hd v h h']
  simp [dotR]

theorem readTwo (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1)
    (axis : C19Neighbor → ℝ) :
    reading q 1 0 (endSite j d) axis =
    axis (c19Reverse d)*exitWork q j d + axis 14*current q 1 0 (endSite j d) 14 := by
  unfold reading
  rw [← Finset.sum_subset (Finset.subset_univ ({c19Reverse d,14} : Finset C19Neighbor)),
    Finset.sum_pair (distinctStep hd)]
  · rfl
  · intro v _ h
    simp at h
    rw [noThird t hb hd v h.1 h.2,mul_zero]

def runHead (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite) (s : ℝ) :=
  packet a e A (depth j) s

def single (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite) (d : C19Neighbor)
    (axis : C19Neighbor → ℝ) (s : ℝ) :=
  contrast a e A (depth j) s {endSite j d} 2 0 axis

theorem sensor (a : Launch) (e : ℝ) {A : Patch} (h : isolated A j)
    (hb : Bath (Stage2.history s)) (hd : rise d = 1) :
    let f := factor (c19Weight d) (headAmp a e j)
    single a e A j d sideways s = (skew d:ℝ)* (f*via j d s) ∧
    single a e A j d forward s =
      f*via j d s + 2*(f*response2 (endSite j d) (nb j d) (lead j) s) := by
  intro f
  have t := initial a e h s
  have first (axis) : single a e A j d axis s =
      reading (runHead a e A j s) 1 0 (endSite j d) axis := by
    rw [single,addTick a e A (depth j) (s:=s) (endSite j d) 1 axis]
    have z : contrast a e A (depth j) s {endSite j d} 1 0 axis = 0 := by
      have eq : ∀ v, current (runHead a e A j s) 0 0 (endSite j d) v = 0 := by
        intro v
        have m : depth j < depth (endSite j d) := by rw [endDepth j hd]; omega
        have n : depth j < depth (nb (endSite j d) v) := by
          rw [stepDepth,endDepth j hd]; have := (bounds v).1; omega
        have p := toAxial (t.now _ m) (hb.axis 1 _)
        have r := toAxial (t.now _ n) (hb.axis 1 _)
        rw [current,quiet (q:=runHead a e A j s) (n:=0) p,quiet (q:=runHead a e A j s) (n:=0) r]
        ring
      rw [transverseOnly]
      change window (runHead a e A j s) _ _ _ _ = _
      simp [window,reading,eq]
    rw [z,zero_add]
    rfl
  have l : sideways (c19Reverse d) = (skew d:ℝ) := by
    unfold sideways skew; rw [c19_reverse_coord,c19_reverse_coord]; push_cast; ring
  have r : forward (c19Reverse d) = 1 := by
    unfold forward; rw [c19_reverse_coord,c19_reverse_coord]
    unfold rise at hd
    push_cast
    have hh : (c19Coord 1 d:ℝ)+c19Coord 2 d = 1 := by exact_mod_cast hd
    linarith
  rw [first,first,runHead,readTwo t hb hd,readTwo t hb hd,exitExact t hb hd,otherExact t hb hd,l,r,
    show sideways 14 = 0 by norm_num [sideways,c19Coord],
    show forward 14 = 2 by norm_num [forward,c19Coord],zero_mul,add_zero,one_mul]
  exact ⟨rfl,rfl⟩

end LightDeflection.Dynamic
