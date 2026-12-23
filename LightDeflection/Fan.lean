import LightDeflection.Head
import LightDeflection.WorkOrder
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ} {d : C19Neighbor}

theorem pullLaw (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1)
    (l : CubicSite) (hl : depth j < depth l) :
    let i := endSite j d
    pullC (q 2) i l 0 = (q 2).chi l 0 * yc (matter2 i s) (matter2 l s) ∧
    pullP (q 2) i l 0 = (q 2).chi l 0 * yp (reg2 i s) (matter2 l s) := by
  intro i
  have eq : same (q 2) (Stage2.history s 2) i := endpointQuiet t hb hd
  have left := firstMatter t hb l hl
  have zero := (hb.axis 2 l).2.2.1
  simp [pullC,pullP,adj_formula,wedge,eq.1,eq.2,left,zero,yc,yp,matter2,
    reg2,
    (hb.axis 2 l).2.2.2]
  ring_nf
  trivial

theorem others (t : Starting q j s u) (hd : rise d = 1) (v : C19Neighbor)
    (h : v ≠ c19Reverse d) (h' : v ≠ 14) :
    (q 2).chi (nb (endSite j d) v) 0 = 0 := by
  rw [firstField t _ (by rw [stepDepth,endDepth j hd]; have := (bounds v).1; omega)]
  have z (x) := paths j hd v x h h'
  simp [z]

private theorem twoBonds (t : Starting q j s u) (hd : rise d = 1)
    (f : CubicSite → ℂ) :
    (∑ v : C19Neighbor, (c19Weight v:ℂ) *
      ((q 2).chi (nb (endSite j d) v) 0 * f (nb (endSite j d) v))) =
      (c19Weight d:ℂ) * (gain*u*f (lead j)) + (c19Weight d:ℂ)*(gain*u)*f (nb j d) := by
  let g := fun v : C19Neighbor => (c19Weight v:ℂ) *
    ((q 2).chi (nb (endSite j d) v) 0 * f (nb (endSite j d) v))
  have r : ∑ v ∈ ({c19Reverse d,14} : Finset C19Neighbor), g v = ∑ v, g v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ h
    simp at h
    simp [g,others t hd v h.1 h.2]
  change (∑ v, g v) = _
  rw [← r,Finset.sum_pair (distinctStep hd)]
  have m : nb (endSite j d) (c19Reverse d) = lead j := reverseSite _ _
  have n : nb (endSite j d) 14 = nb j d := backStep j d
  have a : (q 2).chi (lead j) 0 = gain*u := by
    rw [lead,atNeighbor t 17 (by decide)]
    norm_num [c19Weight]
  simp only [g,m,n,a,weightBack,atNeighbor t d (by omega : 0 < rise d)]
  norm_num [c19Weight]

theorem twoKicks (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1) :
    let i := endSite j d
    let w : ℂ := c19Weight d
    let A := gain*u
    let U := matter2 (lead j) s
    let V := matter2 (nb j d) s
    dc q 1 i 0 = gain*(w*(A*yc (matter2 i s) U)+w*A*yc (matter2 i s) V) ∧
    dp q 1 i 0 = gain*(w*(A*yp (reg2 i s) U)+w*A*yp (reg2 i s) V) := by
  intro i w A U V
  have old := toAxial (t.now i (by unfold i; rw [endDepth j hd]; omega)) (hb.axis 1 i)
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 i)
  have h (v : C19Neighbor) : depth j < depth (nb i v) := by
    unfold i; rw [stepDepth,endDepth j hd]; have := (bounds v).1; omega
  obtain ⟨a,b⟩ := forceAtRest t.free 1 i old now
  constructor
  · rw [a]
    apply congrArg (gain * ·)
    apply Eq.trans _ (twoBonds t hd (fun l => yc (matter2 i s) (matter2 l s)))
    exact Finset.sum_congr rfl fun v _ => congrArg ((c19Weight v:ℂ)* ·) (pullLaw t hb hd _ (h v)).1
  · rw [b]
    apply congrArg (gain * ·)
    apply Eq.trans _ (twoBonds t hd (fun l => yp (reg2 i s) (matter2 l s)))
    exact Finset.sum_congr rfl fun v _ => congrArg ((c19Weight v:ℂ)* ·) (pullLaw t hb hd _ (h v)).2

def exitWork (q : History) (j : CubicSite) (d : C19Neighbor) :=
  current q 1 0 (endSite j d) (c19Reverse d)

theorem exitExact (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1) :
    exitWork q j d = factor (c19Weight d) (gain*u)*via j d s := by
  let i := endSite j d
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 i)
  have m : nb i (c19Reverse d) = lead j := reverseSite _ _
  have am : (q 2).chi (lead j) 0 = gain*u := by
    rw [lead,atNeighbor t 17 (by decide)]
    norm_num [c19Weight]
  obtain ⟨ac,ap⟩ := pullLaw t hb hd (lead j) (by rw [leadDepth]; omega)
  obtain ⟨c,p⟩ := twoKicks t hb hd
  change current q 1 0 i (c19Reverse d) = _
  rw [current,weightBack,m,quiet (q:=q) (n:=1) now,sub_zero,feed,ac,ap,am,c,p]
  exact linkWork _ _ _ _ _ _

end LightDeflection.Dynamic
