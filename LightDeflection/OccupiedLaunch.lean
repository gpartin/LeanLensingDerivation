import LightDeflection.OccupiedPhases
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2
open scoped LeanEinstein.Stage2

theorem base : pop0^2 = bath ∧ massA radius0 pop0 = K ∧ massB radius0 pop0 = χref^2 + bath := by
  have h : bath0 = bath := by norm_num [bath0,slope0,radius0,radial,bath,Stage2.slope,w]
  have sq : pop0^2 = bath := by rw [pop0,h,Real.sq_sqrt background_interior.1.le]
  refine ⟨sq,?_,?_⟩
  · simp only [massA,loadR,Complex.normSq_ofReal,map_zero,add_zero,← pow_two,sq]
    unfold K radial radius0 w
    ring
  · simp [massB,loadP,Complex.normSq_ofReal,← pow_two,sq,radius0]
    ring

theorem ambient (i : CubicSite) (n : ℕ) :
    (history 0 n).chi i 2 = alpha^n * (radius0:ℂ) ∧
    (history 0 n).psi i 2 = beta^n * (pop0:ℂ) := by
  have a : alpha = V2.harmonicPhaseStep (1/19) K := by rw [alpha,base.2.1]; rfl
  have b : beta = V2.harmonicPhaseStep (1/19) (χref^2+bath) := by rw [beta,base.2.2]; rfl
  have p : Real.sqrt bath = pop0 := by
    rw [← base.1,Real.sqrt_sq reference_data.2.2.1.le]
  have hp : pop 0 i = bath := by simp [pop,population,radius,K]
  have hr : rad 0 i = χref := by simp [rad,radius]
  rw [a,b]
  constructor
  · change V2.clockAmplitude 1 (1/19) K n * ((rad 0 i:ℂ)*haloDirection 2) = _
    simp [V2.clockAmplitude,hr,haloDirection,basis,radius0]
  · change V2.clockAmplitude (pop 0 i) (1/19) (rad 0 i^2+pop 0 i) n * haloDirection 2 = _
    simp [V2.clockAmplitude,hp,hr,haloDirection,basis,p]

def symbol (e : ℝ) := LeanDirac.c19TransportSymbol (Wave.scale e LightDeflection.Dynamic.direction)

set_option maxHeartbeats 1500000 in
theorem diagonal (e : ℝ) :
    symbol e = 32*(1-Real.cos e) + 4*(1-Real.cos (2*e)) := by
  unfold symbol LeanDirac.c19TransportSymbol
  simp_rw [LeanDirac.c19Character,LeanDirac.normSq_one_sub_exp_I]
  norm_num [LeanDirac.C19Neighbor,LeanDirac.c19PhaseAngle,LeanDirac.c19Coord,
    LeanDirac.c19Weight,Wave.scale,LightDeflection.Dynamic.direction,Fin.sum_univ_succ]
  ring_nf
  rw [Real.cos_neg]
  ring

theorem launchSymbol : symbol (Real.pi/3) = 22 := by
  rw [diagonal,Real.cos_two_mul,Real.cos_pi_div_three]
  norm_num

theorem zeroSlope {x : ℝ → ℝ} {s : ℝ} (hx : HasDerivAt x s 0) (hz : x 0 = 0)
    (eq : ∀ᶠ k : ℝ in 𝓝[>] 0, shell (symbol k) (x k)) : s = 0 := by
  obtain ⟨_,_,_,a,_,b,_⟩ := reference_rotors
  apply LeanMetric.slow alpha beta radius0 pop0 a.ne' b.ne' x (fun k => dt^2*symbol k) s hx hz _ _ eq
  · simp_rw [diagonal]
    simpa using! (((((hasDerivAt_id' (0:ℝ)).cos.const_sub 1).const_mul 32).add
      ((((hasDerivAt_id' (0:ℝ)).const_mul 2).cos.const_sub 1).const_mul 4)).const_mul (dt^2))
  · simp [diagonal]

abbrev ray := LightDeflection.Dynamic.direction
abbrev phase := Wave.phaseStep ray (Real.pi/3)

theorem launchBand : alpha.re < (circle phase).re := by
  have l := light_band 22 (by norm_num)
  have e := Wave.phase_exact ray (Real.pi/3)
  change 2*(1-Real.cos phase) = dt^2 * symbol (Real.pi/3) at e
  rw [launchSymbol] at e
  change alpha.re < Real.cos phase
  linarith

def grid : LeanDirac.C19Lattice CubicSite where
  neighbor := nb
  neighbor_reverse := by
    intro i d
    have e : LeanDirac.c19Reverse d = c19Reverse d := by fin_cases d <;> rfl
    rw [e]
    exact reverseSite _ _

def profile (e : ℝ) (i : CubicSite) :=
  Wave.carrier (mode exampleLaunch) (LeanDirac.latticePhase (Wave.scale e ray) i - 0) 0

theorem spatial (e : ℝ) : Eigen grid (profile e) (symbol e) := by
  intro i
  have h := Wave.spatial_balance (mode exampleLaunch) (Wave.scale e ray) 0 i 0
  change 2 * scalarC19Laplacian infiniteGeometry (profile e) i =
      (symbol e:ℂ) * (profile e i - ((0:ℝ):ℂ)) at h
  rw [Complex.ofReal_zero,sub_zero] at h
  rw [neg_mul,← h,LeanMetric.lap]
  unfold scalarC19Laplacian
  rw [← mul_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  change _ = -((LeanDirac.c19Weight d:ℂ)*(profile e i-profile e (grid.neighbor i d)))
  ring

/-- Each root yields a spatially realized solution of the coupled tangent
step on the same lattice as the incident Maxwell wave. -/
theorem nativeMode {x : ℝ} (h : seen 22 x) :
    ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧ ∀ n : ℕ, ∀ i : CubicSite,
      let f := profile (Real.pi/3)
      let out := LeanMetric.step dt grid (fun _ => alpha^(n+1)*radius0)
        (fun _ => beta^(n+1)*pop0) (fun j => alpha^n*(star (circle x)*U*f j))
        (fun j => beta^n*(star (circle x)*V*f j))
        (fun j => alpha^(n+1)*(U*f j)) (fun j => beta^(n+1)*(V*f j))
      out.chi i 0 = alpha^(n+2)*(circle x*U*f i) ∧
      out.psi i 0 = beta^(n+2)*(circle x*V*f i) := by
  obtain ⟨ua,ub,_,_,_,_,a,b⟩ := reference_rotors
  have f := spatial (Real.pi/3)
  rw [launchSymbol] at f
  have c := (bounds (L:=22) (by norm_num) (by norm_num)).2.2.2.1
  obtain ⟨U,V,p,q,g,k⟩ := amplitudes _ _ _ _ _ _ _ a b c.ne' h.1
  exact ⟨U,V,p,q,fun n i => wave_step _ _ _ f _ _ _ _ _ _ _ _ n i ua ub g k⟩

end LightDeflection.Dynamic.Flyby.Modes
