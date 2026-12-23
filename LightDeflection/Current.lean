import LightDeflection.Work
import LightDeflection.Packet
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev History := ℕ → Q
def dc (q : History) (n : ℕ) (i : CubicSite) (k : Fin 3) :=
  (q (n+2)).chi i k - (q n).chi i k
def dp (q : History) (n : ℕ) (i : CubicSite) (k : Fin 3) :=
  (q (n+2)).psi i k - (q n).psi i k
def feed (q : History) (n : ℕ) (k : Fin 3) (i j : CubicSite) :=
  dotR (pullC (q (n+1)) i j k) (dc q n i k) +
  dotR (pullP (q (n+1)) i j k) (dp q n i k)

/-- Incoming oriented work. Reverse the endpoints to obtain opposite sign. -/
def current (q : History) (n : ℕ) (k : Fin 3) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (feed q n k i (nb i d) - feed q n k (nb i d) i) / 2

def localWork (q : History) (n : ℕ) (k : Fin 3) (i : CubicSite) :=
  dotR (onC (q (n+1)) i k) (dc q n i k)/2 +
  dotR (onP (q (n+1)) i k) (dp q n i k)/2 +
  ∑ d : C19Neighbor, c19Weight d *
    ((feed q n k i (nb i d) + feed q n k (nb i d) i)/2 - feed q n k i i)

def motion (q : History) (n : ℕ) (k : Fin 3) (i : CubicSite) :=
  kinetic ((q n).chi i k) ((q (n+1)).chi i k) +
  kinetic ((q n).psi i k) ((q (n+1)).psi i k)

theorem reverseCurrent (q : History) (n : ℕ) (k : Fin 3) (i : CubicSite) (d : C19Neighbor) :
    current q n k (nb i d) (c19Reverse d) = -current q n k i d := by
  rw [current,current,reverseSite,show c19Weight (c19Reverse d) = c19Weight d by fin_cases d <;> rfl]
  ring

theorem ledger {q : History} (h : Stage1.FreelyEvolves Wave.tick q)
    (n : ℕ) (k : Fin 3) (i : CubicSite) :
    motion q (n+1) k i - motion q n k i =
      localWork q n k i + ∑ d, current q n k i d := by
  let x := q (n+1)
  let c := kickC (x.psi i) (x.chi i) (lap (W x) i) (lap x.chi i) k
  let p := kickP (x.psi i) (x.chi i) (lap (W x) i) k
  have step : motion q (n+1) k i - motion q n k i =
      dotR c (dc q n i k)/2 + dotR p (dp q n i k)/2 := by
    unfold motion dc dp
    rw [show n+1+1=n+2 by rfl,forced h n,advance_formula]
    simp only [advanceRow_formula]
    rw [add_sub_add_comm]
    exact congrArg₂ (· + ·) (tickWork _ _ c) (tickWork _ _ p)
  rw [step,show c = _ from (decompose x i k).1,show p = _ from (decompose x i k).2,
    resolveWork,resolveWork,localWork,add_add_add_comm]
  conv_rhs => rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold current feed
  dsimp only [x]
  ring

end LightDeflection.Dynamic
