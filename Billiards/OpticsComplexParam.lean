module

public import Billiards.OpticsComplexChain

@[expose] public section

/-!
# Holomorphic dependence of every normal

Finite and infinite plans are treated at once. Bounds are independent
of both the index and the length of the plan. Only the pattern of cuts
has to be fixed when the geometric data vary holomorphically.
-/

noncomputable section

open Filter Topology

namespace Billiards.Optics.CRow

structure Family (D : Set ℂ) (ρ : ℂ → ℂ) (S : ℂ → Plan) : Prop where
  valid : ∀ z ∈ D, Valid (S z) (ρ z)
  hol : ∀ z ∈ D, DifferentiableAt ℂ ρ z
  rowHol : ∀ i z, z ∈ D → DifferentiableAt ℂ (fun w => (S w i).base) z
  prev : ∀ z i, (S z i).prevOn = (S 0 i).prevOn
  next : ∀ z i, (S z i).nextOn = (S 0 i).nextOn

variable {D : Set ℂ} {ρ : ℂ → ℂ} {S : ℂ → Plan}

theorem pick_hol {X : ℂ → Point} {b : ℂ → Bool} {z : ℂ}
    (h : ∀ w, b w = b 0) (hX : DifferentiableAt ℂ X z) :
    DifferentiableAt ℂ (fun w => pick (b w) (X w)) z := by
  have hc : b = fun _ => b 0 := funext h
  rw [hc]
  cases b 0
  · exact differentiableAt_const _
  · exact hX

theorem Family.approx_hol (H : Family D ρ S) (n : ℕ) (i : ℤ) (z : ℂ) (hz : z ∈ D) :
    DifferentiableAt ℂ (fun w => approx (S w) (ρ w) n i) z := by
  induction n generalizing i with
  | zero => exact differentiableAt_const _
  | succ n ih =>
    have hb := approx_bound _ (H.valid z hz) n
    simp only [approx, sweep]
    exact step_hol (H.valid z hz i) (H.hol z hz) (H.rowHol i z hz) (ih i)
      (pick_hol (fun w => H.prev w i) (ih (i-1)))
      (pick_hol (fun w => H.next w i) (ih (i+1)))
      (hb i) (pick_two _ (hb (i-1))) (pick_two _ (hb (i+1)))

theorem Family.uniform (H : Family D ρ S) (i : ℤ) :
    TendstoUniformlyOn (fun n z => approx (S z) (ρ z) n i)
      (fun z => normals (S z) (ρ z) i) atTop D := by
  have huc : UniformCauchySeqOn (fun n z => approx (S z) (ρ z) n i) atTop D := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨k,hk⟩ := (err_tendsto.eventually (gt_mem_nhds hε)).exists
    refine ⟨k, fun n hn m hm z hz => ?_⟩
    rw [dist_eq_norm]
    exact (approx_difference _ (H.valid z hz) i k n m hn hm).trans_lt hk
  apply huc.tendstoUniformlyOn_of_tendsto
  intro z hz
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _)
    (fun n => normals_error (H.valid z hz) n i) err_tendsto)

theorem Family.normals_hol (H : Family D ρ S) (hD : IsOpen D) (i : ℤ) :
    DifferentiableOn ℂ (fun w => normals (S w) (ρ w) i) D :=
  (H.uniform i).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n z hz => (H.approx_hol n i z hz).differentiableWithinAt) hD

end Billiards.Optics.CRow
