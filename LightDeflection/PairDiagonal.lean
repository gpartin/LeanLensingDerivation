import LightDeflection.PairRim
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

def matterDiff (n : ℕ) (s : ℝ) (l : ℕ) (i : CubicSite) :=
  (sample n false s l).psi i 0 - (sample n true s l).psi i 0

def areaDiff (n : ℕ) (s : ℝ) (l : ℕ) (i : CubicSite) :=
  W (sample n false s l) i 1 - W (sample n true s l) i 1

theorem diagonal (n k : ℕ) {s : ℝ} (hb : Bath (Stage2.history s))
    (i : CubicSite) (h : depth i = 2*(k:ℤ)+1) :
    contrast n s (k+2) i = Dynamic.gain * (contrast n s (k+1) (back i) +
      star ((Stage2.history s (k+1)).psi i 2)*areaDiff n s (k+1) (back i)/361) ∧
    matterDiff n s (k+2) i = -Dynamic.gain * star ((Stage2.history s (k+1)).chi i 2) *
      areaDiff n s (k+1) (back i)/361 ∧
    (sample n false s (k+2)).chi i 2 - (sample n true s (k+2)).chi i 2 =
      Dynamic.gain * ((sample n false s (k+1)).chi (back i) 2 -
        (sample n true s (k+1)).chi (back i) 2) := by
  obtain ⟨u,v⟩ := commonLayers n s k i (by omega)
  have other (d : C19Neighbor) (hd : d ≠ 14) :=
    (commonLayers n s k (nb i d) (by
      rw [stepDepth]; have := (Dynamic.bounds d).2.2 hd; omega)).2
  have eq {x y : Q} {j} (t : same x y j) : W x j = W y j := by rw [W,W,t.1,t.2]
  have dw := oneBond (eq v) (fun d hd => eq (other d hd)) 1
  have dr := oneBond v.2 (fun d hd => (other d hd).2)
  obtain ⟨_,r⟩ := untouched n k true hb i (by omega)
  obtain ⟨c,d,p,t⟩ := hb.axis (k+1) i
  unfold contrast Carrier.amp matterDiff areaDiff
  rw [forced (sampleFree n false s) k,forced (sampleFree n true s) k]
  refine ⟨?_,?_,?_⟩
  · simp [advance,advanceRow,kickC,c3Add,c3ScaleReal,adj,u.2,v.1,v.2,dr,dw,r.1,r.2,t,Dynamic.gain]
    ring
  · simp [advance,advanceRow,kickP,c3Add,c3ScaleReal,adj,u.1,v.1,v.2,dw,r.1,r.2,d,Dynamic.gain]
    ring
  · simp [advance,advanceRow,kickC,c3Add,c3ScaleReal,adj,u.2,v.1,v.2,dr,r.1,r.2,p,t,Dynamic.gain]
    ring

theorem axialMatch (n k : ℕ) {s : ℝ} (hb : Bath (Stage2.history s))
    (i : CubicSite) (h : depth i = 2*(k:ℤ)+1) :
    (sample n false s (k+2)).psi i 2 = (Stage2.history s (k+2)).psi i 2 ∧
    (sample n true s (k+2)).psi i 2 = (Stage2.history s (k+2)).psi i 2 ∧
    (sample n false s (k+2)).chi i 2 = (sample n true s (k+2)).chi i 2 := by
  have p (rev) := untouched n k rev hb i (by omega)
  refine ⟨(axialUpdate (sampleFree n false s) hb k i (p false).1 (p false).2).1,
    (axialUpdate (sampleFree n true s) hb k i (p true).1 (p true).2).1,?_⟩
  clear p
  induction k generalizing i with
  | zero =>
    have b : depth (back i) ≤ 0 := by rw [retreat]; omega
    have a (x : ℝ) : Wave.carrier (mode exampleLaunch) x 2 = (↑(Real.sqrt 360):ℂ) := by
      apply Complex.ext <;> simp [Wave.carrier,mode,exampleLaunch,Wave.profile,Wave.tangent]
    apply sub_eq_zero.mp
    rw [(diagonal n 0 hb i h).2.2]
    simp only [sample,releaseWave,cross,evolve,Dynamic.join,b,ite_true,truncateWave,signalAt]
    split <;> simp [a]
  | succ k ih =>
    apply sub_eq_zero.mp
    rw [(diagonal n (k+1) hb i h).2.2,ih (back i) (by rw [retreat]; omega),sub_self,mul_zero]

theorem wedgeLaw (n k : ℕ) {s : ℝ} (hb : Bath (Stage2.history s))
    (i : CubicSite) (h : depth i = 2*(k:ℤ)+1) :
    areaDiff n s (k+2) i =
      (Stage2.history s (k+2)).psi i 2 * contrast n s (k+2) i -
      (sample n false s (k+2)).chi i 2 * matterDiff n s (k+2) i := by
  obtain ⟨a,b,c⟩ := axialMatch n k hb i h
  simp [areaDiff,W,wedge,contrast,Carrier.amp,matterDiff,a,b,c]
  ring

end LightDeflection.Marker
