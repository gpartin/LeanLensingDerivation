import LightDeflection.BandSign
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ)

def slab (j : CubicSite) (n : ℕ) := strip (reach (tandem j) (n+1)) 2 4

theorem slabCut (n : ℕ) {w : Bond} (hw : evenBond w) :
    meter raw j s 2 w n - meter raw j s 4 w n =
      ∑ i ∈ slab j n, ∑ d, w i d * Carrier.across (setup j) s n i d := by
  rw [meter,meter,unfiltered,unfiltered,Carrier.cut _ _ _ _ hw,Carrier.cut _ _ _ _ hw]
  simp only [slab,setup,pair,downstream,strip,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

def drift (n : ℕ) (i : CubicSite) :=
  (∑ d, sideways d * Carrier.across (setup j) s n i d)/2

def shiftBalance (z : ℝ) (n : ℕ) :=
  (contrast raw j n 2 s - z * meter raw j s 2 mass n) -
  (contrast raw j n 4 s - z * meter raw j s 4 mass n)

def storage (z : ℝ) (n : ℕ) :=
  ∑ i ∈ slab j n, (arm (lateral j) i - z) * Carrier.energy (lit (setup j) s) n i

def steering (z : ℝ) (n : ℕ) :=
  ∑ i ∈ slab j n,
    (-(arm (lateral j) i - z) * Carrier.work (setup j) s n i - drift j s n i)

theorem initialDark (hj : depth j = -2) (n : ℕ) {i : CubicSite} (hi : i ∈ slab j n) :
    Carrier.energy (lit (setup j) s) 0 i = 0 := by
  have h := (Finset.mem_filter.mp hi).2.1
  apply Carrier.offEnergy
  intro a
  have p := narrow j (N:=1) (i:=i) a
  have q := abs_nonneg (lateral i - lateral j)
  omega

theorem slabIdentity (hj : depth j = -2) (z : ℝ) (n : ℕ) :
    shiftBalance j s z n = storage j s z n + steering j s z n := by
  let w := offset (lateral j)
  have m (t) : contrast raw j n t s = meter raw j s t w n := by rw [fromForces]; rfl
  rw [shiftBalance,m,m,show ∀ a b c d : ℝ, a-z*b-(c-z*d) = a-c-z*(b-d) by
    intros; ring,slabCut j s n (evenOffset (lateral j)),slabCut j s n evenMass]
  rw [storage,steering,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have e := Carrier.atSite (setup j) s n i
  rw [initialDark j s hj n hi,sub_zero] at e
  rw [e,drift]
  have eq : ∑ d, w i d * Carrier.across (setup j) s n i d =
      arm (lateral j) i * (∑ d, Carrier.across (setup j) s n i d) -
        (∑ d, sideways d * Carrier.across (setup j) s n i d)/2 := by
    rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [show w = offset (lateral j) from rfl,offset,armStep (lateral j) i d]
    ring
  rw [eq]
  simp only [mass,one_mul]
  ring

theorem storageBound (z : ℝ) (n : ℕ) :
    |storage j s z n| ≤ (1+|z|) * band j s n := by
  rw [storage,band,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold slab strip
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  have pos := Carrier.positive (lit (setup j) s) n i
  split
  · rename_i h
    rw [abs_mul,abs_of_nonneg pos,← mul_assoc,bandWeight,ite_eq_left (by omega),lever]
    apply mul_le_mul_of_nonneg_right _ pos
    exact (abs_sub _ _).trans (by nlinarith [mul_nonneg (abs_nonneg z) (abs_nonneg (arm (lateral j) i))])
  · exact mul_nonneg (by positivity) (mul_nonneg (bandPositive _ _) pos)


theorem residualGone (fade : Tendsto (band j s) atTop (𝓝 0)) (z : ℝ) :
    Tendsto (storage j s z) atTop (𝓝 0) := by
  have h := fade.const_mul (1+|z|)
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  exact Eventually.of_forall (fun n => by rw [Real.norm_eq_abs]; exact storageBound j s z n)

def nearCenter := totalSide raw j s 2 / totalPower raw j s 2

/-- At the final near-plane center, storage drops out. This only
requires convergence of the combined steering term. -/
theorem slabLimit (hj : depth j = -2) {N : ℕ} {C : ℝ}
    (fade : Tendsto (band j s) atTop (𝓝 0)) (h : releaseBound j s N C)
    (p : 0 < totalPower raw j s 2) (q : 0 < totalPower raw j s 4) :
    Tendsto (steering j s (nearCenter j s)) atTop
      (𝓝 (-(2*totalPower raw j s 4)*finalDirection raw j s)) := by
  have a := (simultaneous j s fade h).1
  obtain ⟨u,v⟩ := exactReadout raw j s 2 a (Or.inl rfl)
  obtain ⟨w,x⟩ := exactReadout raw j s 4 a (Or.inr rfl)
  let z := nearCenter j s
  have k := ((v.1.sub (u.1.const_mul z)).sub (x.1.sub (w.1.const_mul z))).sub
    (residualGone j s fade z)
  have e : (totalSide raw j s 2 - z * totalPower raw j s 2) -
      (totalSide raw j s 4 - z * totalPower raw j s 4) - 0 =
      -(2*totalPower raw j s 4)*finalDirection raw j s := by
    unfold z nearCenter finalDirection
    field_simp
    ring
  rw [e] at k
  apply k.congr
  intro n
  change shiftBalance j s z n - storage j s z n = steering j s z n
  rw [slabIdentity j s hj,add_sub_cancel_left]

theorem slabSign (hj : depth j = -2) {N : ℕ} {C b : ℝ}
    (fade : Tendsto (band j s) atTop (𝓝 0)) (h : releaseBound j s N C)
    (p : 0 < totalPower raw j s 2) (q : 0 < totalPower raw j s 4)
    (out : Tendsto (steering j s (nearCenter j s)) atTop (𝓝 b)) :
    finalDirection raw j s < 0 ↔ 0 < b := by
  rw [tendsto_nhds_unique out (slabLimit j s hj fade h p q)]
  have a : -(2*totalPower raw j s 4) < 0 := by exact neg_neg_of_pos (by positivity)
  exact ⟨mul_pos_of_neg_of_neg a,fun v => neg_of_mul_pos_right v a.le⟩

end LightDeflection.Dynamic.Flyby.Modes
