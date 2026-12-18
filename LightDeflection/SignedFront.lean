import LightDeflection.FirstPlane
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

private theorem frontCurrent {q u : History} {i : CubicSite} {n : ℕ}
    (a : same (q n) (u n) i) (b : same (q (n+1)) (u (n+1)) i)
    (c : same (q (n+2)) (u (n+2)) i) (d : same (q n) (u n) (back i))
    (e : same (q (n+1)) (u (n+1)) (back i)) (quietI : axial (q (n+1)) i) :
    (∑ k, (current q n k i 14 - current u n k i 14)) =
      -dotR ((q (n+1)).chi i 2)
        ((q (n+2)).chi (back i) 2 - (u (n+2)).chi (back i) 2)/2 := by
  have eq (k) : feed q n k i (back i) = feed u n k i (back i) := by
    simp only [feed,pullC,pullP,dc,dp,W,a.1,a.2,b.1,b.2,c.1,c.2,e.1,e.2]
  have row (k) : current q n k i 14 - current u n k i 14 =
      -dotR ((q (n+1)).chi i k) ((q (n+2)).chi (back i) k - (u (n+2)).chi (back i) k)/2 := by
    rw [current,current,show c19Weight 14 = 1 by norm_num [c19Weight,LeanDirac.c19Weight],← show back i = nb i 14 from rfl,eq]
    have z : W (u (n+1)) i = 0 := by rw [W,← b.1,← b.2]; exact axialArea quietI
    have short (v : History) (h : W (v (n+1)) i = 0) :
        feed v n k (back i) i = dotR ((v (n+1)).chi i k) (dc v n (back i) k) := by
      have zero (x : C3) : adj x 0 = 0 := by funext l; fin_cases l <;> simp [adj]
      simp [feed,pullC,pullP,h,zero,dotR]
    rw [short q (axialArea quietI),short u z,b.2,dc,dc,d.2]
    simp only [dotR,star_sub,mul_sub,Complex.sub_re]
    ring
  simp [Fin.sum_univ_three,row,quietI.1,quietI.2.1,dotR]


variable (a : Launch) (e : ℝ) (j : CubicSite) {s : ℝ}

theorem biasLaw (hb : Bath (history s)) (N : ℕ) :
    let p := nose j N
    (lit (pair a e j) s (N+1)).chi p 2 - (blank (pair a e j) s (N+1)).chi p 2 =
    gain^N * ((a.bias:ℂ)-19) := by
  induction N with
  | zero =>
    simp [lit,blank,pair,packet,cross,join,evolve,source,prepared,tandem,nose,
      (launchData a e j).2.1,vacuum]
  | succ N ih =>
    let i := nose j (N+1)
    have hi : depth i = depth j + 2*((N:ℤ)+1) := by simp [i,atDepth]
    have x := (atTip a e (tandem j) (depth j) hb N i hi).regulator
    have y := (atTip a e ∅ (depth j) hb N i hi).regulator
    have hi' : back i = nose j N := by rw [show i = _ from nextNose j N]; exact reverseSite _ 17
    rw [hi'] at x y
    change (packet a e (tandem j) (depth j) s (N+1)).chi (nose j N) 2 -
      (packet a e ∅ (depth j) s (N+1)).chi (nose j N) 2 = _ at ih
    change (packet a e (tandem j) (depth j) s (N+2)).chi i 2 -
      (packet a e ∅ (depth j) s (N+2)).chi i 2 = _
    rw [pow_succ']
    linear_combination x - y + gain * ih

theorem signedFront (hb : Bath (history s)) (n : ℕ) :
    scan (pair a e j) (station j (n+1)) mass s (n+1) =
      -dotR ((history s (n+1)).chi (nose j (n+2)) 2) (gain^(n+1)*((a.bias:ℂ)-19))/2 := by
  let r := pair a e j
  let i := nose j (n+2)
  have di := atDepth j (n+2)
  have bi : back i = nose j (n+1) := by rw [show i = _ from nextNose j (n+1)]; exact reverseSite _ 17
  have off {l : CubicSite} {N : ℕ} (p : depth j + 2*(N:ℤ) < depth l) :
      l ∉ reach (tandem j) N := by
    intro h
    have := narrow j h
    have := abs_nonneg (lateral l-lateral j)
    omega
  have a1 := compact a e (tandem j) (depth j) s n i (off (by unfold i; omega))
  have a2 := compact a e (tandem j) (depth j) s (n+1) i (off (by unfold i; omega))
  have a3 := compact a e (tandem j) (depth j) s n (back i) (off (by rw [bi,atDepth]; omega))
  have now : same (lit r s (n+1)) (history s (n+1)) i :=
    (cone (cut:=depth j) (a:=source a e (tandem j)) (free _ _ _) hb.free n i).2 (by unfold i; omega)
  have ax : axial (lit r s (n+1)) i := by rw [axial,now.1,now.2]; exact hb.axis _ _
  have w := frontCurrent (q:=lit r s) (u:=blank r s) (n:=n) (i:=i)
    a1.1 a1.2 a2.2 a3.1 a3.2 ax
  refine (lastLink a e j s n).trans (w.trans ?_)
  have law : (lit r s (n+2)).chi (nose j (n+1)) 2 -
      (blank r s (n+2)).chi (nose j (n+1)) 2 = _ := biasLaw a e j hb (n+1)
  rw [now.2,bi,law]

end LightDeflection.Dynamic.Flyby
