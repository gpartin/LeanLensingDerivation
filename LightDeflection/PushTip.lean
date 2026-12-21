import LightDeflection.PushLink
import LightDeflection.PushSpring
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

variable {q b : ℕ → Q} {i : CubicSite}

theorem passAxial (hq : Stage1.FreelyEvolves (1/19) q) (hb : Bath b)
    (start : ∀ k, depth i < depth k → same (q 1) (b 1) k)
    (edge : ∀ k, depth i < depth k → same (q 2) (b 2) k) :
    (q 3).chi (lead i) 2 - (b 3).chi (lead i) 2 =
    (2/361:ℂ)*((q 2).chi i 2 - (b 2).chi i 2) := by
  have a := edge (lead i) (by rw [leadDepth]; omega)
  have dn (d : C19Neighbor) (hd : d ≠ 14) : same (q 2) (b 2) (nb (lead i) d) := by
    apply edge
    rw [stepDepth,leadDepth]
    have := (bounds d).2.2 hd
    omega
  have l := oneBond a.2 (fun d hd => (dn d hd).2) 2
  rw [show back (lead i) = i from reverseSite i 17] at l
  have t := start (lead i) (by rw [leadDepth]; omega)
  have p := (hb.axis 2 (lead i)).2.2
  rw [show q 3 = _ from forced hq 1,show b 3 = _ from forced hb.free 1]
  simp [advance,advanceRow,kickC,c3Add,c3ScaleReal,adj,t.2,a.1,a.2,l,p.1,p.2,
    Wave.tick,ApprovedLight.step]
  ring

theorem beyond (hq : Stage1.FreelyEvolves (1/19) q) (hb : Bath b)
    (start : ∀ k, depth i < depth k → same (q 1) (b 1) k)
    (edge : ∀ k, depth i < depth k → same (q 2) (b 2) k)
    (k : CubicSite) (hk : depth (lead i) < depth k) : same (q 3) (b 3) k := by
  rw [leadDepth] at hk
  rw [show q 3 = _ from forced hq 1,show b 3 = _ from forced hb.free 1]
  apply locality (1/19) (start k (by omega)) (edge k (by omega))
  intro d
  apply edge
  rw [stepDepth]
  have := (bounds d).1
  omega

def later (q : ℕ → Q) (n : ℕ) := fun k => q (n+k)

theorem lateFree (h : Stage1.FreelyEvolves (1/19) q) (n : ℕ) :
    Stage1.FreelyEvolves (1/19) (later q n) := fun m => h (n+m)

theorem lateBath (h : Bath b) (n : ℕ) : Bath (later b n) :=
  ⟨lateFree h.free n,fun m => h.axis (n+m),fun m => h.radius (n+m),
    fun m => h.bound (n+m),fun m => h.present (n+m)⟩

def frontAt (q b : ℕ → Q) (i : CubicSite) (n : ℕ) :=
  ∀ k, depth (nose i n) < depth k → same (q (n+1)) (b (n+1)) k ∧
    same (q (n+2)) (b (n+2)) k

theorem frontAll (hq : Stage1.FreelyEvolves (1/19) q) (hb : Bath b)
    (h : frontAt q b i 0) (n : ℕ) : frontAt q b i n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro k hk
    rw [nextNose] at hk
    refine ⟨(ih _ (by rw [leadDepth] at hk; omega)).2,?_⟩
    exact beyond (i:=nose i n) (lateFree hq n) (lateBath hb n)
      (fun l a => (ih l a).1) (fun l a => (ih l a).2) k hk

theorem frontAmplitude (hq : Stage1.FreelyEvolves (1/19) q) (hb : Bath b)
    (h : frontAt q b i 0) (n : ℕ) :
    (q (n+2)).chi (nose i n) 2 - (b (n+2)).chi (nose i n) 2 =
      (2/361:ℂ)^n * ((q 2).chi i 2 - (b 2).chi i 2) := by
  induction n with
  | zero => simp [nose]
  | succ n ih =>
    have z := frontAll hq hb h n
    rw [nextNose,pow_succ',mul_assoc,← ih]
    exact passAxial (i:=nose i n) (lateFree hq n) (lateBath hb n)
      (fun l a => (z l a).1) (fun l a => (z l a).2)

end LightDeflection.Matter
