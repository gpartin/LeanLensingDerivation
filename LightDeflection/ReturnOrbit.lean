import LightDeflection.ExitBalance
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


/-- A test of what the free equations alone enforce, without a Maxwell
or gravity preparation. A single matter oscillator in the chi-zero sector. -/
def oscillator (p : CubicSite) (a : ℝ) : Q :=
  ⟨fun i => if i = p then ![(a:ℂ),0,0] else 0, fun _ => 0⟩
def nextValue (a b : ℝ) := 2*b-a-b^3/361

theorem oscillatorArea (p : CubicSite) (a : ℝ) : W (oscillator p a) = 0 := by
  funext i k
  fin_cases k <;> simp [wedge,oscillator]

theorem scalarStep (p : CubicSite) (a b : ℝ) :
    advance Wave.tick (oscillator p a) (oscillator p b) = oscillator p (nextValue a b) := by
  have zero (i : CubicSite) : lap (0 : CubicSite → C3) i = 0 := by
    funext k; simp [Stage1.InfiniteDynamics.lap,scalarC19Laplacian]
  have spring (i) : lap (oscillator p b).chi i = 0 := zero i
  rw [advance_formula]
  apply congrArg₂ (fun x y => (⟨x,y⟩ : Q)) <;> funext i k
  · simp only [oscillatorArea,zero]
    by_cases h : i = p
    · subst i
      fin_cases k <;> simp [advanceRow_formula,oscillator,kickP_formula,c3Add,c3ScaleReal,
        adj_formula,density,
        Fin.sum_univ_three,Wave.tick,ApprovedLight.step,nextValue,Complex.normSq_apply]; ring
    · fin_cases k <;> simp [advanceRow_formula,oscillator,kickP_formula,c3Add,c3ScaleReal,
      adj_formula,h]
  · simp only [oscillatorArea,zero,spring]
    fin_cases k <;> simp [oscillator,advanceRow_formula,kickC_formula,c3Add,c3ScaleReal,adj_formula]

theorem amplitudes : ∃ a b : ℝ, 0 < a ∧ b < -a ∧ nextValue a a = b ∧
    nextValue a b = a ∧ nextValue b a = a := by
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (a:=(1:ℝ)) (b:=2) (by norm_num)
    (f:=fun x => x^3) (by fun_prop) (show (2:ℝ) ∈ Set.Icc (1^3) (2^3) by norm_num)
  change t^3 = 2 at eq
  have gt : 1 < t := by
    by_contra! h
    have := pow_le_pow_left₀ (by linarith [ht.1] : 0 ≤ t) h 3
    linarith
  let a := Real.sqrt (361*(1+t))
  have p : 0 < a := by unfold a; positivity
  have sq : a^2 = 361*(1+t) := Real.sq_sqrt (by positivity)
  have cube : a^3 = a*(361*(1+t)) := by rw [← sq]; ring
  refine ⟨a,-t*a,p,by nlinarith,?_,?_,?_⟩
  · unfold nextValue; rw [cube]; ring
  · unfold nextValue; rw [mul_pow,show (-t)^3 = -2 by rw [show (-t)^3 = -(t^3) by ring,eq],cube]; ring
  · unfold nextValue; rw [cube]; ring

def triple (p : CubicSite) (a b : ℝ) (n : ℕ) := oscillator p (if n % 3 = 1 then b else a)

theorem tripleFree (p : CubicSite) {a b : ℝ}
    (ab : nextValue a a = b) (ba : nextValue a b = a) (aa : nextValue b a = a) :
    Stage1.FreelyEvolves Wave.tick (triple p a b) := by
  intro n
  have step : triple p a b (n+2) = advance Wave.tick (triple p a b n) (triple p a b (n+1)) := by
    rw [triple,triple,triple,scalarStep]
    congr 1
    split_ifs <;> first | omega | exact ab.symm | exact ba.symm | exact aa.symm
  rw [step]
  exact native _ _ _

end LightDeflection.Dynamic
