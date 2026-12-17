import LightDeflection.Certificate
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


theorem tailVanishes {f : ℕ → ℝ} (h : Summable f) :
    Tendsto (fun N => ∑' n, f (n+N)) atTop (𝓝 0) := by
  have p := h.hasSum.tendsto_sum_nat.const_sub (∑' n, f n)
  rw [sub_self] at p
  apply p.congr
  intro N
  rw [← h.sum_add_tsum_nat_add N,add_sub_cancel_left]

/-- Under finite square costs the field test is also necessary at some cutoff.
The cutoff need not be the same for different pulses. -/
theorem survivalIff {q : History} {D : Patch}
    (t : Summable (squareCost q D sideways)) (s : Summable (squareCost q D forward)) :
    (0 < integrated q D forward ∧ integrated q D sideways < 0) ↔
      ∃ N, (∑' n, squareCost q D forward (n+N)) < partialRecord q D forward N ∧
        (∑' n, squareCost q D sideways (n+N)) < -partialRecord q D sideways N := by
  constructor
  · rintro ⟨light,turns⟩
    have p := (tailVanishes s).eventually
      (gt_mem_nhds (show 0 < integrated q D forward / 2 by linarith))
    have b := (tailVanishes t).eventually
      (gt_mem_nhds (show 0 < -integrated q D sideways / 2 by linarith))
    obtain ⟨N,hs,ht⟩ := (p.and b).exists
    refine ⟨N,?_,?_⟩
    · linarith only [hs,(abs_le.mp (energyEstimate s N).2).2]
    · linarith only [ht,(abs_le.mp (energyEstimate t N).2).1]
  · rintro ⟨N,hs,ht⟩
    have h := fullDirection N t s hs ht
    exact ⟨h.1,h.2.1⟩

set_option maxHeartbeats 900000 in
/-- A sign test permitting cancellation, without an absolute bound.
The limits are of chronological sums, not arbitrary rearrangements. -/
theorem balanceIff (q : History) (D : Patch) {a b : ℝ}
    (t : Tendsto (halfScreen q D sideways) atTop (𝓝 0))
    (s : Tendsto (halfScreen q D forward) atTop (𝓝 0))
    (ht : Tendsto (fun N => ∑ n ∈ Finset.range N, outstanding q D sideways n) atTop (𝓝 a))
    (hs : Tendsto (fun N => ∑ n ∈ Finset.range N, outstanding q D forward n) atTop (𝓝 b)) :
    (∃ T S, passed q D sideways T ∧ passed q D forward S ∧ T < 0 ∧ 0 < S) ↔
    a < -carried q D sideways ∧ -carried q D forward < b := by
  have pt : passed q D sideways (carried q D sideways + a) := by
    rw [passageIff q D sideways _ t,add_sub_cancel_left]
    exact ht
  have ps : passed q D forward (carried q D forward + b) := by
    rw [passageIff q D forward _ s,add_sub_cancel_left]
    exact hs
  constructor
  · rintro ⟨T,S,u,v,neg,pos⟩
    unfold passed at u v pt ps
    have e := tendsto_nhds_unique u pt
    have f := tendsto_nhds_unique v ps
    rw [e] at neg
    rw [f] at pos
    exact ⟨by linarith only [neg],by linarith only [pos]⟩
  · rintro ⟨x,y⟩
    exact ⟨_,_,pt,ps,by linarith only [x],by linarith only [y]⟩

end LightDeflection.Dynamic
