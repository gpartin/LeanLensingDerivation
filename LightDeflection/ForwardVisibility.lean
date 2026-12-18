import LightDeflection.BrightPlane
import LightDeflection.EscapeSign
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem visibleLink {q b : History} {n : ℕ} {i : CubicSite}
    (hb : Bath b) (t : Arrival q b n i) (l : Live (q (n+2)) i) :
    Carrier.amp q (n+2) i ≠ 0 ∨ Carrier.amp q (n+1) (back i) ≠ 0 := by
  by_contra! bad
  unfold Carrier.amp at bad
  have z := t.chi
  rw [bad.1,bad.2,zero_add] at z
  have g : W (q (n+1)) (back i) 1 = 0 := by
    simpa [gainNe,hb.present] using z.symm
  have p := l.signal.resolve_left (not_not.mpr bad.1)
  apply p
  rw [t.psi,g]
  ring

theorem visibleEnergy {q : History} {n : ℕ} {i : CubicSite}
    (quiet : Carrier.amp q n i = 0)
    (h : Carrier.amp q (n+1) i ≠ 0 ∨ Carrier.amp q n (back i) ≠ 0) :
    0 < Carrier.energy q n i := by
  let link (d : C19Neighbor) := c19Weight d *
    Carrier.linkEnergy (Carrier.amp q n i) (Carrier.amp q (n+1) i)
      (Carrier.amp q n (nb i d)) (Carrier.amp q (n+1) (nb i d))
  have nn (d) : 0 ≤ link d := by
    exact mul_nonneg (by unfold c19Weight; split <;> norm_num)
      (div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num))
  rw [Carrier.energy]
  conv_rhs => arg 1; rw [quiet,sub_zero]
  by_cases h1 : Carrier.amp q (n+1) i = 0
  · apply add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f:=link) (fun d _ => nn d) (Finset.mem_univ 14))
    have old := h.resolve_left (not_not.mpr h1)
    unfold link
    rw [Carrier.linkEnergy,h1,sub_zero]
    exact mul_pos (by norm_num [c19Weight]) (div_pos (add_pos_of_pos_of_nonneg
      (Complex.normSq_pos.mpr old) (Complex.normSq_nonneg _)) (by norm_num))
  · apply add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (Complex.normSq_pos.mpr h1))
    simpa only [link] using (Finset.sum_nonneg (s:=Finset.univ) (f:=link) (fun d _ => nn d))

theorem liveEnergy {q b : History} {n : ℕ} {i : CubicSite}
    (hb : Bath b) (t : Arrival q b n i) (l : Live (q (n+2)) i) (z : LightDeflection.Dynamic.axial (q (n+1)) i) :
    0 < Carrier.energy q (n+1) i :=
  visibleEnergy (n:=n+1) (q:=q) (i:=i) z.1 (visibleLink hb t l)

variable (j : CubicSite) {s : ℝ}

attribute [local irreducible] Carrier.energy

theorem tipEnergy (hb : Bath (Stage2.history s)) (n : ℕ) :
    0 < Carrier.energy (packet exampleLaunch (Real.pi/3) (tandem j) (depth j) s) (n+1) (nose j (n+1)) := by
  have dep : depth (nose j (n+1)) = depth j + 2*((n:ℤ)+1) := by simp [atDepth]
  have arr := atTip exampleLaunch (Real.pi/3) (tandem j) (depth j) hb n (nose j (n+1)) dep
  have live := (spot exampleLaunch (Real.pi/3) (tandem j) (depth j) hb (n+1) (nose j (n+1))
    (atDepth j (n+1)) (by rw [findSeed]; exact (tandemTip j).1)).1
  have z := packetCone exampleLaunch (Real.pi/3) (tandem j) (depth j) hb n (nose j (n+1)) (by omega)
  exact liveEnergy hb arr live z

theorem liftTip (e : ℕ → CubicSite → ℝ)
    (all : ∀ k, 0 < e (k+1) (nose j (k+1))) (n : ℕ) (hn : 0 < n) :
    0 < e n (nose j n) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hm]
  exact all m

theorem strictlyForward (hb : Bath (Stage2.history s)) {n : ℕ} (hn : 0 < n)
    {t : ℤ} (near : depth j < t) (far : t ≤ depth j + 2*(n:ℤ)) :
    0 < frontEnergy j s t n ∧ 0 < frontMoment j s t (ahead j) n := by
  have p : 0 < frontEnergy j s t n := by
    have h : nose j n ∈ downstream (cloud j n) t :=
      Finset.mem_filter.mpr ⟨reachMono _ (Nat.le_succ n) (reached j n),by rw [atDepth]; exact far⟩
    rw [frontEnergy,Carrier.volume]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f:=Carrier.energy (lit (setup j) s) n)
      (fun i _ => Carrier.positive _ _ i) h)
    have e : lit (setup j) s = packet exampleLaunch (Real.pi/3) (tandem j) (depth j) s := rfl
    rw [e]
    exact liftTip j (Carrier.energy (packet exampleLaunch (Real.pi/3) (tandem j) (depth j) s))
      (tipEnergy j (s:=s) hb) n hn
  exact ⟨p,lt_of_lt_of_le (mul_pos (sub_pos.mpr (by exact_mod_cast near)) p)
    (frontDepth j s t n)⟩

theorem weakForward :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n : ℕ, 0 < n → ∀ t : ℤ, depth j < t → t ≤ depth j + 2*(n:ℤ) →
      0 < frontEnergy j s t n ∧ 0 < frontMoment j s t (ahead j) n := by
  filter_upwards [environment] with s hs
  exact fun _ hn _ ht h => strictlyForward j hs.1 hn ht h

end LightDeflection.Dynamic.Flyby.Modes
