import LightDeflection.RaySupport
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def bathAt (j l : CubicSite) (s : ℝ) := if depth j < depth l then matter2 l s else 0

def pathMass (j i : CubicSite) (d : C19Neighbor) := c19Weight d * rayWeight j (nb i d)

def pathsTo (j i : CubicSite) (s : ℝ) := ∑ d : C19Neighbor,
  (pathMass j i d : ℂ) * yc (matter2 i s) (bathAt j (nb i d) s)

def launchGain (j : CubicSite) := gain * (gain * tipAmp j)

variable {j : CubicSite} {s : ℝ}

theorem layerMatter (hb : Bath (Stage2.history s)) (i : CubicSite) (hi : depth j ≤ depth i) :
    let p := (lit (setup j) s 2).psi i
    p 0 = 0 ∧ p 1 = 0 ∧ p 2 = bathAt j i s := by
  have t := initial exampleLaunch (Real.pi/3) (tandemTip j) s
  rcases hi.eq_or_lt with h|h
  · have prev : (lit (setup j) s 0).psi i = 0 := by
      simp [lit,setup,pair,packet,cross,evolve,join,source,prepared,h]
    have now : (lit (setup j) s 1).psi i = 0 := by
      simp [lit,setup,pair,packet,cross,evolve,join,source,prepared,h]
    have z : W (lit (setup j) s 1) = 0 := t.flat
    have free : Stage1.FreelyEvolves Wave.tick (lit (setup j) s) := t.free
    have eq : (lit (setup j) s 2).psi i = 0 := by
      change (lit (setup j) s (0+2)).psi i = 0
      rw [forced free 0]
      funext k
      simp only [advance,advanceRow,prev,now,z]
      fin_cases k <;> simp [kickP,lap,scalarC19Laplacian,adj,c3Add,c3ScaleReal]
    simp [eq,bathAt,h]
  · have eq : (lit (setup j) s 2).psi i = (Stage2.history s 2).psi i := firstMatter t hb i h
    simp only [eq,bathAt,ite_eq_left h]
    exact ⟨(hb.axis 2 i).2.2.1,(hb.axis 2 i).2.2.2,rfl⟩

theorem alongBond {q : Q} {i l : CubicSite} (x : q.psi i 1 = 0) (z : q.psi l 0 = 0) :
    pullC q i l 0 = q.chi l 0 * yc (q.psi i 2) (q.psi l 2) := by
  simp [pullC,adj,W,wedge,x,z,yc]
  ring

theorem emission {q : History} (h : Stage1.FreelyEvolves Wave.tick q) (i : CubicSite)
    (old : (q 1).chi i 0 = 0) (now : (q 2).chi i 0 = 0)
    (a : (q 2).psi i 1 = 0) (b : (q 2).psi i 0 = 0) :
    (q 3).chi i 0 = gain * ∑ d, (c19Weight d:ℂ) * pullC (q 2) i (nb i d) 0 := by
  have z : pullC (q 2) i i 0 = 0 := by rw [alongBond a b,now,zero_mul]
  change (q (1+2)).chi i 0 = _
  rw [forced h 1]
  simp only [advance,advanceRow,(decompose (q 2) i 0).1,onC,old,now,bonds,z,sub_zero,gain]
  ring

theorem thirdLayer (hb : Bath (Stage2.history s)) {i : CubicSite}
    (h : depth j + 2 ≤ depth i) (side : lateral i ≠ lateral j) :
    launchField j s 3 i = launchGain j * pathsTo j i s := by
  have t := initial exampleLaunch (Real.pi/3) (tandemTip j) s
  have old := (toAxial (t.now i (by omega)) (hb.axis 1 i)).1
  have ne : i ≠ j := fun e => side (congrArg lateral e)
  have now : launchField j s 2 i = 0 := by rw [firstLayer j s i (by omega) ne,deepDark h side]; simp
  obtain ⟨u,v,w⟩ := layerMatter (j:=j) hb i (by omega)
  have g := emission (q:=lit (setup j) s) t.free i old now v u
  change (lit (setup j) s 3).chi i 0 = _
  rw [g,pathsTo,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have lo : depth j ≤ depth (nb i d) := by
    rw [stepDepth]; have := (LightDeflection.Dynamic.bounds d).1; omega
  have n : nb i d ≠ j := by
    intro e
    have r := congrArg depth e
    rw [stepDepth] at r
    have t14 : d = 14 := by
      by_contra nh
      have := (LightDeflection.Dynamic.bounds d).2.2 nh
      omega
    have y := congrArg lateral e
    rw [lateralStep,t14,show skew 14 = 0 by rfl,add_zero] at y
    exact side y
  obtain ⟨u',_,w'⟩ := layerMatter (j:=j) hb _ lo
  have amp : (lit (setup j) s 2).chi (nb i d) 0 = _ := firstLayer j s _ lo n
  rw [alongBond v u',w,w',amp,show bathAt j i s = matter2 i s from ite_eq_left (by omega),pathMass,launchGain]
  push_cast
  ring

end LightDeflection.Dynamic.Flyby.Modes
