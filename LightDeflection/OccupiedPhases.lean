import LeanMetric.Reference
import LeanMetric.Wave
import LightDeflection.CarrierPass
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev seen (L x : ℝ) := Seen alpha beta dt radius0 pop0 L x
abbrev shell (L x : ℝ) := det alpha beta radius0 pop0 (dt^2*L) x = 0

theorem bounds {L : ℝ} (lo : 0 < L) (hi : L ≤ 96) :
    0 < dt^2*L ∧ dt^2*L*m11 pop0 < 1/2 ∧ dt^2*L*m22 radius0 < 1/2 ∧
    0 < dt^2*L*LeanMetric.mix radius0 pop0 ∧ dt^2*L*LeanMetric.mix radius0 pop0 < 1/2 := by
  obtain ⟨r,R,p,P,_⟩ := reference_data
  have t : 0 < dt^2*L := by unfold dt; positivity
  have th : dt^2*L < 0.27 := by unfold dt; linarith
  refine ⟨t,?_,?_,mul_pos t (by unfold LeanMetric.mix; positivity),?_⟩
  · linarith only [th,mul_lt_mul_of_pos_left (show m11 pop0 < 1.2 by unfold m11; nlinarith) t]
  · linarith only [th,mul_lt_mul_of_pos_left (show m22 radius0 < 1 by unfold m22; nlinarith) t]
  · linarith only [th,mul_lt_mul_of_pos_left (show LeanMetric.mix radius0 pop0 < 1 by
      unfold LeanMetric.mix; nlinarith [mul_lt_mul_of_pos_right R p]) t]

theorem directPair {L : ℝ} (lo : 0 < L) (hi : L ≤ 96) :
    ∃ x z, 0 < x ∧ x < z ∧ z < Real.pi/2 ∧ seen L x ∧ seen L z := by
  by_cases low : L ≤ 24
  · exact reference_pair L lo low
  obtain ⟨ua,ub,ar,ai,br,bi,ca,cb⟩ := reference_rotors
  obtain ⟨r,_,p,_⟩ := reference_data
  obtain ⟨t,d,e,_,c⟩ := bounds lo hi
  exact shared_pair _ _ _ _ _ _ ua ub ar ai br bi ca cb r p t d e c

theorem rotorOrder : beta.re < alpha.re ∧ alpha.im < beta.im := by
  obtain ⟨ua,ub,ar,ai,br,bi,_,_⟩ := reference_rotors
  have h : beta.re < alpha.re := by
    obtain ⟨_,_,_,_,_,m,n,_⟩ := reference_data
    unfold alpha beta LeanMetric.rotor dt
    simp only
    linarith
  have u (z : ℂ) (hz : unit z) : z.re*z.re+z.im*z.im=1 := by
    simpa [Complex.mul_re] using congrArg Complex.re hz
  exact ⟨h, by nlinarith only [u _ ua,u _ ub,h,ar,br,ai,bi]⟩

theorem visibleNegative {L x : ℝ} (lo : 0 < L) (hi : L ≤ 96)
    (hx : 0 < x) (xp : x < Real.pi) (e : shell L (-x)) : seen L (-x) := by
  obtain ⟨ua,ub,_,_,_,_,ca,cb⟩ := reference_rotors
  obtain ⟨t,_,_,c,_⟩ := bounds lo hi
  refine shared_root _ _ _ _ _ _ _ ua ub ?_ ca cb c.ne' e
  have ord : LeanMetric.shift beta (-x) < LeanMetric.shift alpha (-x) := by
    unfold LeanMetric.shift
    rw [Real.sin_neg, Real.cos_neg]
    linarith only [mul_lt_mul_of_pos_right rotorOrder.2 (Real.sin_pos_of_pos_of_lt_pi hx xp),
      mul_le_mul_of_nonneg_right rotorOrder.1.le (sub_nonneg.mpr (Real.cos_le_one x))]
  by_contra! a
  have b := ord.trans_le a
  have r := reference_data.1
  have u : 0 < dt^2*L*m11 pop0 := mul_pos t (by unfold m11; positivity)
  have v : 0 < dt^2*L*m22 radius0 := mul_pos t (by unfold m22; positivity)
  have pos : 0 < dt^2*L*m11 pop0*(dt^2*L*m22 radius0) -
      (dt^2*L*LeanMetric.mix radius0 pop0)^2 := by
    have h : 0 < (dt^2*L)^2*radius0^2/361 := by positivity
    unfold m11 m22 LeanMetric.mix
    convert h using 1
    ring
  unfold shell det at e
  linarith only [e,pos,mul_nonneg_of_nonpos_of_nonpos a b.le,
    mul_nonpos_of_nonneg_of_nonpos u.le b.le,mul_nonpos_of_nonneg_of_nonpos v.le a]

theorem oppositePair {L : ℝ} (lo : 0 < L) (hi : L ≤ 96) :
    ∃ x z, -Real.pi < x ∧ x < z ∧ z < 0 ∧ seen L x ∧ seen L z := by
  obtain ⟨_,_,ar,_,br,_,_,_⟩ := reference_rotors
  obtain ⟨r,_,p,_⟩ := reference_data
  obtain ⟨t,d,e,h,c⟩ := bounds lo hi
  have a : 1 < LeanMetric.shift (star alpha) Real.pi - dt^2*L*m11 pop0 := by
    simp [LeanMetric.shift]; linarith
  have b : 1 < LeanMetric.shift (star beta) Real.pi - dt^2*L*m22 radius0 := by
    simp [LeanMetric.shift]; linarith
  have D : 0 < det (star alpha) (star beta) radius0 pop0 (dt^2*L) Real.pi := by
    unfold det
    nlinarith only [a,b,h,c,mul_lt_mul_of_pos_right a (by linarith only [b] :
      0 < LeanMetric.shift (star beta) Real.pi - dt^2*L*m22 radius0)]
  obtain ⟨x,z,hx,xz,zp,ex,ez⟩ := roots _ _ _ _ _ _ r.ne' p.ne' t Real.pi_pos (by linarith only [a]) D
  have flip (y : ℝ) (f : det (star alpha) (star beta) radius0 pop0 (dt^2*L) y = 0) :
      shell L (-y) := by simpa [shell,det,LeanMetric.shift] using f
  exact ⟨-z,-x,neg_lt_neg zp,neg_lt_neg xz,neg_neg_of_pos hx,
    visibleNegative lo hi (hx.trans xz) zp (flip z ez),
    visibleNegative lo hi hx (xz.trans zp) (flip x ex)⟩


/-- Four ordered phase representatives at the original lattice step. -/
theorem four {L : ℝ} (lo : 0 < L) (hi : L ≤ 96) :
    ∃ a b c d, -Real.pi < a ∧ a < b ∧ b < 0 ∧ 0 < c ∧ c < d ∧ d < Real.pi/2 ∧
      seen L a ∧ seen L b ∧ seen L c ∧ seen L d := by
  obtain ⟨a,b,u,v,w,p,q⟩ := oppositePair lo hi
  obtain ⟨c,d,x,y,z,r,s⟩ := directPair lo hi
  exact ⟨a,b,c,d,u,v,w,x,y,z,p,q,r,s⟩

theorem mixedOnly {L x : ℝ} (lo : 0 < L) {U V : ℂ} (nz : U ≠ 0 ∨ V ≠ 0)
    (a : ((LeanMetric.shift alpha x - dt^2*L*m11 pop0 : ℝ) : ℂ)*U +
      coupling dt radius0 pop0 L*V = 0)
    (b : ((LeanMetric.shift beta x - dt^2*L*m22 radius0 : ℝ) : ℂ)*V +
      coupling dt radius0 pop0 L*U = 0) : U ≠ 0 ∧ V ≠ 0 := by
  obtain ⟨hr,_,hp,_⟩ := reference_data
  have h : coupling dt radius0 pop0 L ≠ 0 := by
    unfold coupling dt LeanMetric.mix
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  constructor
  · intro z
    simp only [z,mul_zero,zero_add] at a
    exact nz.elim (fun n => n z) (fun n => (mul_ne_zero h n) a)
  · intro z
    simp only [z,mul_zero,zero_add] at b
    exact nz.elim (fun n => (mul_ne_zero h n) b) (fun n => n z)

end LightDeflection.Dynamic.Flyby.Modes
