import LightDeflection.SignedDrive
import LightDeflection.ReleaseRate
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ)

/-- A positive floor on the signed record suffices even if late
returns prevent us from assuming fade or absolute summability. -/
theorem lowerTransfer (quiet : quietAgain (band j s)) {N : ℕ} {a : ℝ}
    (floor : ∀ i, N ≤ i → a ≤ forceRecord j s i) :
    ∀ n, N ≤ n → a ≤ inwardTransport j s n := by
  intro n hn
  by_contra! bad
  let ε := (a-inwardTransport j s n)/(2*(n:ℝ)+1)
  have pos : 0 < ε := div_pos (sub_pos.mpr bad) (by positivity)
  obtain ⟨m,hm,hg⟩ := quiet ε pos n
  have p := Serial.upper (Serial.negative (signedLaw j s)) hm (b:=-a)
    (fun i hi => neg_le_neg (floor i (hn.trans (Finset.mem_Icc.mp hi).1)))
  have q := (abs_le.mp ((halfBound j s m).trans hg)).1
  have r := mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ 2*n by positivity)
  have eq : ε * (2*(n:ℝ)+1) = a-inwardTransport j s n := div_mul_cancel₀ _ (by positivity)
  linarith only [p,r,eq,pos]

theorem signedCompletion (quiet : quietAgain (band j s)) {D : ℝ}
    (conv : Tendsto (forceRecord j s) atTop (𝓝 D)) :
    Tendsto (inwardTransport j s) atTop (𝓝 D) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*|sidewaysPair j s n|) atTop (𝓝 0) ∧
    (0 < D ↔ ∃ a > (0:ℝ), ∃ N, ∀ n, N ≤ n → a ≤ forceRecord j s n) := by
  obtain ⟨v,r,x,y⟩ := Serial.asymptotic (signedLaw j s) conv
  have z : v = 0 := by
    by_contra h
    have p := abs_pos.mpr h
    obtain ⟨n,hn⟩ := eventually_atTop.mp (r.abs.eventually_const_lt (half_lt_self p))
    obtain ⟨m,hm,a⟩ := quiet (|v|/2) (by positivity) n
    exact (not_lt_of_ge ((halfBound j s m).trans a)) (hn m hm)
  subst v
  simp only [mul_zero,sub_zero] at x y
  refine ⟨y,x,?_⟩
  constructor
  · intro p
    obtain ⟨m,h⟩ := eventually_atTop.mp (conv.eventually_const_lt (half_lt_self p))
    exact ⟨D/2,half_pos p,m,fun k hk => (h k hk).le⟩
  · rintro ⟨a,p,N,g⟩
    exact p.trans_le (ge_of_tendsto conv (eventually_atTop.mpr ⟨N,g⟩))

/-- Exact loss after cutoff N uses only the signed physical drives. -/
def adverse (N m : ℕ) :=
  ∑ k ∈ Finset.range m, (2*((N+k:ℕ):ℝ)+1)*netDrive j s (N+k)

theorem forceTail (N m : ℕ) :
    forceRecord j s (N+m) = forceRecord j s N - adverse j s N m := by
  rw [forceRecord,Finset.sum_range_add,forceRecord,adverse]
  ring

theorem survives (quiet : quietAgain (band j s)) (N : ℕ) {B : ℝ}
    (loss : ∀ m, adverse j s N m ≤ B) (margin : B < forceRecord j s N) :
    ∀ n, N ≤ n → 0 < inwardTransport j s n := by
  have h (i : ℕ) (hi : N ≤ i) : forceRecord j s N - B ≤ forceRecord j s i := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [forceTail]
    exact sub_le_sub_left (loss m) _
  exact fun n hn => (sub_pos.mpr margin).trans_le (lowerTransfer j s quiet h n hn)

/-- The special case of zero source strength is an exact dynamical
control. No time limit or clearance assumption is used. -/
theorem zeroPair (n : ℕ) : sidewaysPair j 0 n = 0 := by
  have e (k) : lit (setup j) 0 k = viewed (lateral j) (lit (setup j) 0 k) := by
    simpa only [lit,setup,pair,tandemSymmetry] using
      packetMirror exampleLaunch (Real.pi/3) (tandem j) (depth j)
        (b:=lateral j) (s:=0) (Or.inr rfl) k
  have h (k i) : launchField j 0 k i = launchField j 0 k (mirror (lateral j) i) :=
    congrArg (fun y : Q => y.chi i 0) (e k)
  let D := strip (cover j n) 2 4
  have wide : sidewaysPair j 0 n = pairing D (launchField j 0 n) (launchField j 0 (n+1)) := by
    have a : reach (tandem j) (n+1) ⊆ cover j n :=
      Finset.Subset.trans (reachMono _ (by omega : n+1 ≤ n+5)) Finset.subset_union_left
    have sub : slab j n ⊆ D := by
      intro i hi
      obtain ⟨p,q⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨a p,q⟩
    apply Finset.sum_subset sub
    intro i hi hin
    have off : i ∉ reach (tandem j) (n+1) :=
      fun x => hin (Finset.mem_filter.mpr ⟨x,(Finset.mem_filter.mp hi).2⟩)
    have b := Carrier.silent (setup j) 0 (N:=n+1) off n (by omega)
    simp [bracket,launchField,b.1,b.2,dotR]
  have sym : reflected (lateral j) D = D := by
    ext i
    have a := flipMember (lateral j) D (mirror (lateral j) i)
    rw [twice] at a
    have b := flipMember (lateral j) (cover j n) i
    rw [coverSym] at b
    rw [a]
    simp only [D,strip,Finset.mem_filter,b,sameDepth]
  rw [wide]
  apply eq_zero_of_neg_eq
  conv_lhs => arg 1; arg 1; rw [← sym]
  rw [pairing,pairing,reflected,Finset.sum_image (Function.Involutive.injective
    (twice (lateral j))).injOn,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  rw [signedWeight,signedWeight,Links.sideFlip,keepWeight,bracket,bracket,← mirroredNeighbor,
    ← h n i,← h (n+1) i,← h n (nb i d),← h (n+1) (nb i d)]
  ring

theorem zeroControl (n : ℕ) :
    netDrive j 0 n = 0 ∧ inwardTransport j 0 n = 0 ∧ forceRecord j 0 n = 0 := by
  have t (k : ℕ) : inwardTransport j 0 k = 0 := by
    induction k with
    | zero => simp [inwardTransport,drift,Carrier.across]
    | succ k ih =>
      have h := transportPair j 0 k
      rwa [ih,sub_zero,zeroPair,zeroPair,zero_add] at h
  rw [← driveLaw,zeroPair,zeroPair,(signedLaw j 0).2,t,zeroPair]
  simp

end LightDeflection.Dynamic.Flyby.Modes
