import LightDeflection.Packet
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) {s : ℝ}

theorem packetCone (hb : Bath (Stage2.history s)) (n : ℕ) (i : CubicSite)
    (hi : c+2*(n:ℤ) < depth i) :
    axial (packet a e A c s (n+1)) i := by
  have t : same (packet a e A c s (n+1)) (Stage2.history s (n+1)) i :=
    (cone (show Stage1.FreelyEvolves Wave.tick (source a e A) from free _ _ _)
      hb.free n i).2 hi
  rw [axial,t.1,t.2]
  exact hb.axis _ _

theorem atTip (hb : Bath (Stage2.history s)) (n : ℕ) (i : CubicSite)
    (hi : depth i = c+2*((n:ℤ)+1)) :
    Arrival (packet a e A c s) (Stage2.history s) n i :=
  incoming (show Stage1.FreelyEvolves Wave.tick (source a e A) from free _ _ _)
    hb.free hb.axis n i hi

private theorem copySeed {x y : Q} {i : CubicSite} {r : ℝ}
    (h : same x y i) (l : Live y i) (u : size y i = r) : Live x i ∧ size x i ≤ r := by
  obtain ⟨a,b,c,d⟩ := l
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rwa [h.1,h.2]
  · rwa [h.2]
  · rwa [h.2]
  · rwa [h.1]
  · rw [size,h.1,h.2]
    exact u.le

theorem spot (hb : Bath (Stage2.history s)) (n : ℕ) (i : CubicSite)
    (hi : depth i = c + 2 * (n : ℤ)) (lit : (back^[n]) i ∈ A) :
    Live (packet a e A c s (n+1)) i ∧
    size (packet a e A c s (n+1)) i ≤ (1/20:ℝ)^n*|a.amp| := by
  induction n generalizing i with
  | zero =>
    have hc : depth i = c := by omega
    have l : i ∈ A := lit
    obtain ⟨live,u,_⟩ := seed a e c (Stage2.history s) i hc
    have t : same (packet a e A c s 1) (run a e c (Stage2.history s) 1) i := by
      simp [same,packet,cross,run,source,Stage1.InfiniteDynamics.evolve,join,hc,prepared,l]
      rfl
    rw [pow_zero,one_mul]
    exact copySeed t live u
  | succ n ih =>
    rw [Function.iterate_succ_apply] at lit
    obtain ⟨h,sm⟩ := ih (back i) (by rw [retreat]; omega) lit
    obtain ⟨live,bd⟩ := transfer hb (atTip a e A c hb n i (by omega)) h
    refine ⟨live,bd.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left sm (by norm_num)

theorem oldAxial (hb : Bath (Stage2.history s)) (n : ℕ) (i : CubicSite)
    (hi : depth i = c + 2 * ((n : ℤ) + 1)) :
    axial (packet a e A c s n) i := by
  cases n with
  | zero =>
    have h : ¬ depth i ≤ c := by omega
    simpa [axial,packet,cross,Stage1.InfiniteDynamics.evolve,join,h] using gravityAxial s 0 i
  | succ n => exact packetCone a e A c hb n i (by omega)

end LightDeflection.Dynamic
