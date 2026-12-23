import LightDeflection.Beam
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def size (x : Q) (i : CubicSite) := ‖x.chi i 0‖ + ‖x.psi i 0‖

structure Live (x : Q) (i : CubicSite) : Prop where
  signal : x.chi i 0 ≠ 0 ∨ x.psi i 0 ≠ 0
  reg : x.chi i 2 ≠ 0
  small : ‖x.chi i 2‖ ≤ 19
  bounded : ‖x.psi i 2‖ ≤ 38

theorem Live.area {x : Q} {i : CubicSite} (h : Live x i) :
    ‖W x i 1‖ ≤ 38*size x i := by
  change ‖x.chi i 0*x.psi i 2 - x.chi i 2*x.psi i 0‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,size]
  nlinarith [mul_le_mul_of_nonneg_left h.bounded (norm_nonneg (x.chi i 0)),
    mul_le_mul_of_nonneg_right h.small (norm_nonneg (x.psi i 0)),norm_nonneg (x.psi i 0)]

theorem transfer {q b : ℕ → Q} {n : ℕ} {i : CubicSite}
    (hb : Bath b) (t : Arrival q b n i) (h : Live (q (n + 1)) (back i)) :
    Live (q (n+2)) i ∧ size (q (n+2)) i ≤ (1/20)*size (q (n+1)) (back i) := by
  have r := hb.radius (n+1) i
  have rn : (b (n+1)).chi i 2 ≠ 0 := norm_pos_iff.mp (by linarith [r.1])
  have d : ‖(q (n+2)).chi i 2 - (b (n+2)).chi i 2‖ < 1 := by
    rw [t.regulator,norm_mul,gainNorm]
    have lim := (hb.radius (n+1) (back i)).2
    linarith [h.small,norm_sub_le ((q (n+1)).chi (back i) 2) ((b (n+1)).chi (back i) 2)]
  have r' := hb.radius (n+2) i
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · by_contra! dead
    obtain ⟨u,v⟩ := dead
    rw [t.psi] at v
    have zero : W (q (n+1)) (back i) 1 = 0 := by
      simpa [gainNe,rn] using v
    rw [t.chi,zero] at u
    have c : (q (n+1)).chi (back i) 0 = 0 := by simpa [gainNe] using u
    have p := h.signal.resolve_left (not_not.mpr c)
    simp [wedge,c,h.reg,p] at zero
  · intro he
    rw [he,zero_sub,norm_neg] at d
    linarith [r'.1]
  · linarith [norm_sub_norm_le ((q (n+2)).chi i 2) ((b (n+2)).chi i 2),r'.2]
  · rw [t.matter]
    exact (hb.bound _ _).le
  · rw [size,t.chi,t.psi,norm_mul,gainNorm,norm_div,norm_mul,norm_mul,norm_neg,gainNorm,norm_star]
    refine le_trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)) _) ?_
    rw [norm_div,norm_mul,norm_star]
    norm_num
    have ha := h.area
    have pw := mul_le_mul_of_nonneg_right (hb.bound (n+1) i).le
        (norm_nonneg (W (q (n+1)) (back i) 1))
    have rw' := mul_le_mul_of_nonneg_right r.2.le (norm_nonneg (W (q (n+1)) (back i) 1))
    unfold size at *
    linarith only [ha,pw,rw',norm_nonneg ((q (n+1)).chi (back i) 0),
      norm_nonneg ((q (n+1)).psi (back i) 0)]

theorem seed (a : Launch) (e : ℝ) (cut : ℤ) (b : ℕ → Q) (i : CubicSite)
    (hi : depth i = cut) :
    Live (cross cut (beam a e) b 1) i ∧ size (cross cut (beam a e) b 1) i = |a.amp| ∧
    W (cross cut (beam a e) b 1) i 1 = 0 := by
  obtain ⟨u,r,w⟩ := launchData a e i
  have en : ‖(beam a e 1).chi i 0‖ = |a.amp| := by
    rw [← Real.sqrt_sq (norm_nonneg _),← Complex.normSq_eq_norm_sq,u,Real.sqrt_sq_eq_abs]
  have pos := norm_pos_iff.mp (en.symm ▸ abs_pos.mpr a.lit : 0 < ‖(beam a e 1).chi i 0‖)
  have hb : |a.bias| ≤ 19 := by nlinarith [sq_abs a.bias,a.radius,sq_nonneg a.amp]
  have hp : (beam a e 1).psi i 0 = 0 := rfl
  have hp' : (beam a e 1).psi i 2 = 0 := rfl
  have eq : same (cross cut (beam a e) b 1) (beam a e 1) i := by simp [same,cross,
    Stage1.InfiniteDynamics.evolve,join,hi]
  refine ⟨⟨Or.inl ?_,?_,?_,?_⟩,?_,?_⟩
  · rwa [eq.2]
  · simp [eq.2,r,a.offset]
  · simpa [eq.2,r] using hb
  · simp [eq.1,hp']
  · simp [size,eq.1,eq.2,en,hp]
  · rwa [W, Stage1.InfiniteDynamics.W,eq.1,eq.2]

theorem front (a : Launch) (e : ℝ) (cut : ℤ) {b : ℕ → Q} (hb : Bath b)
    (n : ℕ) (i : CubicSite) (hi : depth i = cut+2*(n:ℤ)) :
    Live (cross cut (beam a e) b (n+1)) i ∧
    size (cross cut (beam a e) b (n+1)) i ≤ (1/20:ℝ)^n*|a.amp| := by
  induction n generalizing i with
  | zero =>
    obtain ⟨h,u,_⟩ := seed a e cut b i (by omega)
    exact ⟨h,by simp [u]⟩
  | succ n ih =>
    obtain ⟨h,sm⟩ := ih (back i) (by rw [retreat]; omega)
    have t : Arrival (cross cut (beam a e) b) b n i :=
      incoming (Wave.native_wave (mode a) e) hb.free hb.axis n i (by omega)
    obtain ⟨live,bound⟩ := transfer hb t h
    refine ⟨live,bound.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left sm (by norm_num)

end LightDeflection.Dynamic
