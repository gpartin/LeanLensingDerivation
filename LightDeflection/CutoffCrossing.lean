import LightDeflection.OutwardBlock
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Outward work can exceed a reserve without reversing the total.
Here we also require a strictly positive *signed* excess. -/
structure FourBounds (X r a b c d : ℝ) : Prop where
  reserve : -246803*X < r ∧ r < -246802*X
  first : 50143*X < a ∧ a < 50144*X
  second : 55383*X < b ∧ b < 55384*X
  third : 136783*X < c ∧ c < 136784*X
  fourth : 627946*X < d ∧ d < 627947*X

private theorem compare {X r a b c d : ℝ} (v : FourBounds X r a b c d) :
    max a 0 + max b 0 + max c 0 < -r ∧
    -r < max a 0 + max b 0 + max c 0 + max d 0 ∧
    623452*X < r+(a+b+c+d) ∧ r+(a+b+c+d) < 623457*X := by
  rcases v with ⟨⟨u,w⟩,⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨c₁,c₂⟩,⟨d₁,d₂⟩⟩
  rw [max_eq_left (by linarith : 0 ≤ a),max_eq_left (by linarith : 0 ≤ b),
      max_eq_left (by linarith : 0 ≤ c),max_eq_left (by linarith : 0 ≤ d)]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

attribute [local irreducible] along window screen margin Screen.slopeAt
variable (a : Launch) (e : ℝ) (j : CubicSite)

/-- The unverified numerical inputs are explicit premises. Index 16 is
the reading at update 19. The reserve includes all work through update 18. -/
def blockData := FourBounds (margin a j) (signedRate a e j 16)
  (Screen.slopeAt a e j 16) (Screen.slopeAt a e j 17)
  (Screen.slopeAt a e j 18) (Screen.slopeAt a e j 19)

theorem splitRate (K n : ℕ) :
    signedRate a e j (K+n) = signedRate a e j K +
      running (rest (Screen.slopeAt a e j) K) n := by
  rw [signedRate,signedRate,Finset.sum_range_add,add_assoc]
  rfl

theorem fourBudget (data : blockData a e j) :
    cost a e j 16 3 < -signedRate a e j 16 ∧
    -signedRate a e j 16 < cost a e j 16 4 ∧
    623452*margin a j < signedRate a e j 20 ∧ signedRate a e j 20 < 623457*margin a j := by
  rw [show 20 = 16+4 by rfl, splitRate]
  simp only [cost,running,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    zero_add,outward,rest]
  exact compare data

attribute [local irreducible] signedRate cost spent

/-- One interval of positive strengths for every cutoff sign, including
the first reversal. Later convergence is not a premise. -/
theorem firstCrossing (hj : 2 ≤ lateral j) (data : blockData a e j)
    (early : ∀ N ≤ 16, signedRate a e j N < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      (∀ N ≤ 19, window (along a e j s) (screen j) (N+2) 0 sideways < 0) ∧
      0 < window (along a e j s) (screen j) 22 0 sideways ∧
      -window (along a e j s) (screen j) 18 0 sideways < spent a e j 16 4 s ∧
      ¬ persistentSide (along a e j s) j := by
  obtain ⟨gap,excess,lower,_⟩ := fourBudget a e j data
  have pos := lt_trans (mul_pos (by norm_num : (0:ℝ)<623452) (marginPos a hj)) lower
  filter_upwards [finiteSigns a e j hj 16 early,covered a e j 16 3 hj gap,
    (signedLimit a e j hj 20).eventually (lt_mem_nhds pos),overspent a e j 16 4 hj excess,
    reversal a e j hj 20 pos,self_mem_nhdsWithin] with s pre mid h out rev hs
  have u := (lt_div_iff₀ (show 0<s from hs)).mp h
  rw [zero_mul] at u
  refine ⟨?_,u,out,rev⟩
  intro N hn
  by_cases small : N ≤ 16
  · exact pre N small
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 16 ≤ N by omega)
  exact mid k (by omega)

end LightDeflection.Dynamic.Links.Collective
