import LightDeflection.Native
import LeanGravityDerivation.Stage2.PointSource
import LeanMaxwellDerivation.Carrier

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def depth (i : CubicSite) := i 1+i 2
def back (i : CubicSite) := nb i 14

theorem stepDepth (i : CubicSite) (d : C19Neighbor) :
    depth (nb i d) = depth i + (c19Coord 1 d + c19Coord 2 d) := by
  unfold depth
  change i 1 + c19Coord 1 d + (i 2+c19Coord 2 d) = _
  ring

theorem bounds (d : C19Neighbor) :
    -2 ≤ c19Coord 1 d + c19Coord 2 d ∧ c19Coord 1 d + c19Coord 2 d ≤ 2 ∧
    (d ≠ 14 → -2 < c19Coord 1 d + c19Coord 2 d) := by
  revert d
  decide

theorem retreat (i : CubicSite) : depth (back i) = depth i-2 := by
  rw [back,stepDepth]
  rfl

def same (a b : Q) (i : CubicSite) := a.psi i = b.psi i ∧ a.chi i = b.chi i

theorem localLap {x y : CubicSite → C3} {i : CubicSite}
    (hi : x i = y i) (hn : ∀ d, x (nb i d) = y (nb i d)) :
    lap x i = lap y i := by
  funext k
  unfold lap Stage1.InfiniteDynamics.lap scalarC19Laplacian
  exact Finset.sum_congr rfl fun d _ => by
      simp only [hi,show x (infiniteGeometry.neighbor i d) = _ from hn d]

theorem locality {a b x y : Q} {i : CubicSite} (h : ℝ) (old : same a b i)
    (now : same x y i) (around : ∀ d, same x y (nb i d)) :
    same (advance h a x) (advance h b y) i := by
  have w {j} (e : same x y j) : W x j = W y j := by rw [W, Stage1.InfiniteDynamics.W,W,
    Stage1.InfiniteDynamics.W,e.1,e.2]
  have hw := localLap (w now) (fun d => w (around d))
  have hc := localLap now.2 (fun d => (around d).2)
  simp only [same,advance_formula,hw,hc,old.1,old.2,now.1,now.2,and_self]

def join (cut : ℤ) (a b : Q) : Q :=
  ⟨fun i => if depth i ≤ cut then a.psi i else b.psi i,
   fun i => if depth i ≤ cut then a.chi i else b.chi i⟩

def cross (cut : ℤ) (a b : ℕ → Q) :=
  evolve Wave.tick (join cut (a 0) (b 0)) (join cut (a 1) (b 1))

theorem cone {cut : ℤ} {a b : ℕ → Q}
    (ha : Stage1.FreelyEvolves Wave.tick a) (hb : Stage1.FreelyEvolves Wave.tick b)
    (n : ℕ) (i : CubicSite) :
    (depth i ≤ cut-2*(n:ℤ) → same (cross cut a b (n+1)) (a (n+1)) i) ∧
    (cut+2*(n:ℤ) < depth i → same (cross cut a b (n+1)) (b (n+1)) i) := by
  have aux (m : ℕ) (j : CubicSite) :
      (depth j ≤ cut-2*((m-1:ℕ):ℤ) → same (cross cut a b m) (a m) j) ∧
      (cut+2*((m-1:ℕ):ℤ) < depth j → same (cross cut a b m) (b m) j) := by
    induction m using Nat.twoStepInduction generalizing j with
    | zero => simp [cross,Stage1.InfiniteDynamics.evolve,same,join]; grind
    | one => simp [cross,Stage1.InfiniteDynamics.evolve,same,join]; grind
    | more t h0 h1 =>
      have hc : Stage1.FreelyEvolves Wave.tick (cross cut a b) := free _ _ _
      rw [forced hc,forced ha,forced hb]
      constructor
      · intro h
        apply locality _ ((h0 j).1 (by omega)) ((h1 j).1 (by omega))
        intro d
        apply (h1 _).1
        rw [stepDepth]
        have := (bounds d).2.1
        omega
      · intro h
        apply locality _ ((h0 j).2 (by omega)) ((h1 j).2 (by omega))
        intro d
        apply (h1 _).2
        rw [stepDepth]
        have := (bounds d).1
        omega
  simpa using aux (n+1) i

theorem joined {k : Wave.V} (m : Wave.Mode k) (e : ℝ) (cut : ℤ) :
    ∀ᶠ s : ℝ in 𝓝 0,
    let a := Wave.history m e
    let b := Stage2.history s
    let q := cross cut a b
    Stage1.FreelyEvolves Wave.tick q ∧
    ∀ (n : ℕ) i, (depth i ≤ cut-2*(n:ℤ) → same (q (n+1)) (a (n+1)) i) ∧
      (cut+2*(n:ℤ) < depth i → same (q (n+1)) (b (n+1)) i) := by
  filter_upwards [Stage2.point_histories] with s hs
  exact ⟨free _ _ _,cone (Wave.native_wave m e) hs.1⟩

end LightDeflection.Dynamic
