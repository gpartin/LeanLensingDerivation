import LightDeflection.Delayed
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable {q r : History} {j i : CubicSite} {s : ℝ} {u : ℂ}

private theorem silentPair {x y : Q} (a : axial x i) (l : CubicSite) :
    linkPair x y l i = 0 ∧ linkPair y x i l = 0 := by
  simp [linkPair,pullC,pullP,adj_formula,axialArea a,a.1,a.2.2.1,dotR]

private theorem unchangedPair {x y z w : Q} (a : axial x i)
    (b : same x z i) (c : same y w i)
    (d : ∀ v, same x z (nb i v))
    (e : ∀ v, y.psi (nb i v) = w.psi (nb i v))
    (f : ∀ v, x.psi (nb i v) 0 = 0) :
    pump x y i = pump z w i := by
  have az := toAxial (x:=z) (y:=x) ⟨b.1.symm,b.2.symm⟩ a
  have left (v) : linkPair x y i (nb i v) = linkPair z w i (nb i v) := by
    simp only [linkPair,pullC,pullP,W, Stage1.InfiniteDynamics.W,b.1,b.2,c.1,c.2,(d v).1,(d v).2]
  have right (v) : linkPair y x (nb i v) i = linkPair w z (nb i v) i := by
    have z0 : z.psi (nb i v) 0 = 0 := by rw [← (d v).1,f]
    simp [linkPair,pullC,W, Stage1.InfiniteDynamics.W,f,z0,e,c.1,c.2,(d v).2,dotR]
  rw [← driftChanges,← driftChanges,driftEq,driftEq]
  have p : polarization x y i = polarization z w i := by
    simp only [polarization,left,fun l => (silentPair (y:=y) a l).1,
      fun l => (silentPair (y:=w) az l).1,onC,onP,b.1,b.2,c.1,c.2]
  have v : polarization y x i = polarization w z i := by
    simp only [polarization,right,fun l => (silentPair (y:=y) a l).2,
      fun l => (silentPair (y:=w) az l).2,onC,onP,b.1,b.2,c.1,c.2]
  rw [p,v]

theorem firstChangeSite (t : Starting q j s u) (h : MatchedFront q r j)
    (hb : Bath (Stage2.history s)) (hi : i ∈ screen j) :
    pump (q 2) (q 3) i = pump (r 2) (r 3) i := by
  have depthI : depth i = depth j + 3 := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
    exact endDepth j (Finset.mem_filter.mp hd).2
  have deep (v) : depth j < depth (nb i v) := by
    rw [stepDepth,depthI]
    have := (bounds v).1
    omega
  refine unchangedPair (silentEnd t hb hi).2 (h.two i (by omega)) (h.three i (by omega))
    (fun v => h.two _ (deep v)) (fun v => h.matter _ (deep v)) ?_
  intro v
  rw [firstMatter t hb _ (deep v)]
  exact (hb.axis 2 _).2.2.1

theorem firstChangeSum (t : Starting q j s u) (h : MatchedFront q r j)
    (hb : Bath (Stage2.history s)) : changeSum q j 1 = changeSum r j 1 := by
  rw [changeSum,changeSum,Finset.sum_range_one,Finset.sum_range_one]
  unfold changingMoment
  exact Finset.sum_congr rfl fun i hi => congrArg (arm (lateral j) i * ·)
    (firstChangeSite t h hb hi)

theorem sameInitialChange (a : Launch) (e : ℝ) (j : CubicSite)
    (hb : Bath (Stage2.history s)) :
    changeSum (along a e j s) j 1 = changeSum (against a e j s) j 1 :=
  firstChangeSum (q:=along a e j s) (r:=against a e j s)
    (initial a e (tandemTip j) s) (rearDelay a e j s) hb

end LightDeflection.Dynamic
