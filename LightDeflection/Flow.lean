import LightDeflection.Echo
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Work from the area W alone. All fields still solve the same coupled update. -/
def mixedFeed (q : History) (n : ℕ) (i j : CubicSite) :=
  dotR (-adj ((q (n+1)).psi i) (W (q (n+1)) j) 0 / 361) (dc q n i 0) +
  dotR (pullP (q (n+1)) i j 0) (dp q n i 0)

def mixedLink (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (mixedFeed q n i (nb i d) - mixedFeed q n (nb i d) i) / 2

def project (J : CubicSite → C19Neighbor → ℝ) (D : Patch) (v : C19Neighbor → ℝ) :=
  ∑ i ∈ D, ∑ d, v d * J i d

def coupledAt (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  project (mixedLink q n) D v

def outstanding (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  coupledAt q D v (n+2) + 2 * halfScreen q D v (n+3)

theorem splitLink (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    current q n 0 i d = halfLink q n i d + halfLink q (n+1) i d + mixedLink q n i d := by
  have split (i j) : feed q n 0 i j = mixedFeed q n i j +
      dotR ((q (n+1)).chi j 0) ((q (n+2)).chi i 0) -
      dotR ((q (n+1)).chi j 0) ((q n).chi i 0) := by
    simp only [feed,mixedFeed,pullC,neg_div,dc,dotR,star_sub,sub_mul,mul_sub,
      neg_mul,Complex.sub_re,Complex.neg_re]
    ring
  have sym (a b) : dotR a b = dotR b a := by simp [dotR,Complex.mul_re]; ring
  rw [current,split,split,halfLink,halfLink,mixedLink,sym ((q n).chi (nb i d) 0),
    sym ((q n).chi i 0)]
  ring

theorem splitStep (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :
    window q D (n+1) 0 v = window q D n 0 v +
      (halfScreen q D v n + halfScreen q D v (n+1) + coupledAt q D v n) := by
  simp only [window,Finset.sum_range_succ,reading,splitLink,mul_add,Finset.sum_add_distrib,
    halfScreen,halfRead,coupledAt,project]
  ac_rfl

theorem throughWindow (q : History) (D : Patch) (v : C19Neighbor → ℝ) (N : ℕ) :
    window q D (N+2) 0 v = window q D 2 0 v + halfScreen q D v 2 +
      (∑ n ∈ Finset.range N, outstanding q D v n) - halfScreen q D v (N+2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show n.succ+2 = n+2+1 by omega,splitStep q D v (n+2),Finset.sum_range_succ,
      outstanding,show n+3 = n+2+1 by rfl,ih]
    ring

end LightDeflection.Dynamic
