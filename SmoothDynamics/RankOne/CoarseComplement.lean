/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseDisk
public import SmoothDynamics.RankOne.ChartFamily
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# A uniform retraction onto the zero fiber

If a retraction R has linear part P and its straightening has inverse e,
then e((1-P)z) retracts the ambient disk onto the fiber of zero. On that
fiber the straightening itself is (1-P)z. This avoids selecting a basis
of the kernel, including when the kernel depends on the center.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : X → E → E}

omit [MetricSpace X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An auxiliary estimate on the source of a straightening. -/
private theorem chart_inj {x : X} {r : ℝ} {φ : X → E → E}
    (hl : ∀ z ∈ closedBall (0 : E) r, ∀ w ∈ closedBall (0 : E) r,
      ‖z - w‖ ≤ 2 * ‖φ x z - φ x w‖) : InjOn (φ x) (closedBall 0 r) := by
  intro z hz w hw he
  have h := hl z hz w hw
  rw [he, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

private theorem complementary_linear (h : Germ v) :
    Germ (fun x ↦ ContinuousLinearMap.id ℝ E - fderiv ℝ (v x) 0) := by
  obtain ⟨B, _, hb⟩ := h.derivative_bound
  have hq : Continuous (fun x ↦ ContinuousLinearMap.id ℝ E - fderiv ℝ (v x) 0) :=
    continuous_const.sub h.continuous_linear_part
  apply Germ.linear hq (B := ‖ContinuousLinearMap.id ℝ E‖ + B)
  intro x
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (hb.self_of_nhds x))

private theorem straighten_unit (h : OnDisk v 1)
    (hid : ∀ x, ∀ z ∈ ball 0 1, v x (v x z) = v x z) :
    ∃ e : X → E → E, Germ e ∧
      (∀ x, fderiv ℝ (e x) 0 = ContinuousLinearMap.id ℝ E) ∧
      ∀ᶠ z in 𝓝 (0 : E), ∀ x, let P := fderiv ℝ (v x) 0
        v x (e x z) = e x (P z) ∧ (v x z = z → e x (P z) = z) ∧
        (v x z = 0 → e x (z - P z) = z) := by
  let := FiniteDimensional.completeSpace ℝ E
  let P := fun x ↦ fderiv ℝ (v x) 0
  let φ := fun x ↦ retractChart (v x) (P x)
  have hP (x : X) (z : E) : P x (P x z) = P x z :=
    derivative_projection (h.zero x) (h.germ.derivative x)
      (Eventually.mono (ball_mem_nhds _ one_pos) (hid x)) z
  have hPG : Germ (fun x ↦ P x) := by
    obtain ⟨B, _, hb⟩ := h.germ.derivative_bound
    exact Germ.linear h.germ.continuous_linear_part (hb.self_of_nhds)
  obtain ⟨_, hd⟩ := h.dense
  obtain ⟨r, e, _, hr, hr1, hD, he⟩ := hd.uniform_chart_pair
    (fun x _ ↦ h.zero x) (fun x _ ↦ hid x)
  have hφ (x) : φ x 0 = 0 := by simp [φ, retractChart, h.zero]
  have hinj (x) : InjOn (φ x) (closedBall 0 r) := chart_inj (φ := φ) (he x).2.2
  have hright (x) : EqOn (φ x ∘ e x) id (ball 0 (r / 2)) := (he x).2.1
  have he0 (x) : e x 0 = 0 := by
    have hb : (0 : E) ∈ ball 0 (r / 2) := mem_ball_self (half_pos hr)
    exact hinj x (ball_subset_closedBall ((he x).1 hb)) (mem_closedBall_self hr.le)
      ((show φ x (e x 0) = 0 from hright x hb).trans (hφ x).symm)
  have heG := Germ.of_dense (half_pos hr) hD he0
  have hde (x) : fderiv ℝ (e x) 0 = ContinuousLinearMap.id ℝ E := by
    have hder : HasFDerivAt (φ x) (ContinuousLinearMap.id ℝ E) (e x 0) := by
      rw [he0]
      exact retractChart_derivative (h.germ.derivative x) (hP x)
    have heq : φ x ∘ e x =ᶠ[𝓝 (0 : E)] id :=
      Eventually.mono (ball_mem_nhds _ (half_pos hr)) (fun _ hz ↦ hright x hz)
    have hh := (hder.comp 0 (heG.derivative x)).unique
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).congr_of_eventuallyEq heq)
    simpa only [ContinuousLinearMap.id_comp] using hh
  refine ⟨e, heG, hde, ?_⟩
  have hr₀ : ∀ᶠ z in 𝓝 (0 : E), z ∈ ball 0 r := ball_mem_nhds _ hr
  have hr₂ : ∀ᶠ z in 𝓝 (0 : E), z ∈ ball 0 (r / 2) := ball_mem_nhds _ (half_pos hr)
  have hQ := complementary_linear h.germ
  filter_upwards [hr₀, hr₂, hPG.small hr₂, hQ.small hr₂,
    (h.germ.comp heG).small hr₀] with z hz hz' hp hq hv
  intro x
  have hfix : φ x (e x z) = z := hright x hz'
  have hfp : φ x (e x (P x z)) = P x z := hright x (hp x)
  have hfq : φ x (e x (z - P x z)) = z - P x z := hright x (hq x)
  have hp' := ball_subset_closedBall ((he x).1 (hp x))
  refine ⟨?_, ?_, ?_⟩
  · have ht : φ x (v x (e x z)) = P x (φ x (e x z)) :=
      retractChart_intertwines (hP x) (hid x _ (ball_subset_ball hr1.le ((he x).1 hz')))
    apply hinj x (ball_subset_closedBall (hv x)) hp'
    rw [comp_apply, ht, hfix, hfp]
  · intro hvz
    apply hinj x hp' (ball_subset_closedBall hz)
    rw [hfp]
    simp [φ, retractChart, hvz]
  · intro hvz
    have hm : e x (z - P x z) ∈ ball 0 r := (he x).1 (hq x)
    apply hinj x (ball_subset_closedBall hm) (ball_subset_closedBall hz)
    rw [hfq]
    simp [φ, retractChart, hvz]

omit [FiniteDimensional ℝ E] in
theorem Germ.rescale (h : Germ v) (a : ℝ) : Germ (rescaled v a) :=
  (dilate a⁻¹).comp (h.comp (dilate a))

/-- Uniform straightening of both children of a retraction. -/
theorem Germ.straighten (h : Germ v) (hid : ∀ᶠ z in 𝓝 (0 : E), ∀ x, v x (v x z) = v x z) :
    ∃ e : X → E → E, Germ e ∧
      (∀ x, fderiv ℝ (e x) 0 = ContinuousLinearMap.id ℝ E) ∧
      ∀ᶠ z in 𝓝 (0 : E), ∀ x, let P := fderiv ℝ (v x) 0
        v x (e x z) = e x (P z) ∧ (v x z = z → e x (P z) = z) ∧
        (v x z = 0 → e x (z - P z) = z) := by
  obtain ⟨r, hr⟩ := h.disk
  obtain ⟨a, ha, hs⟩ := Metric.mem_nhds_iff.mp hid
  let b := min a r
  have hb : 0 < b := lt_min ha hr.pos
  have hw : OnDisk (rescaled v b) 1 :=
    (hr.source hb (min_le_right a r)).target b⁻¹
  have hh (x) (z) (hz : z ∈ ball (0 : E) 1) :
      rescaled v b x (rescaled v b x z) = rescaled v b x z := by
    have h' : ∀ x, v x (v x (b • z)) = v x (b • z) := hs (dilate_mem hb (min_le_left a r) hz)
    simp only [rescaled, smul_inv_smul₀ hb.ne', h' x]
  obtain ⟨e, he, hd, hinv⟩ := straighten_unit hw hh
  refine ⟨rescaled e b⁻¹, he.rescale _, fun x ↦ ?_, ?_⟩
  · rw [rescaled_derivative (inv_pos.mpr hb), smul_zero, hd]
  have hlim : Tendsto (fun z : E ↦ b⁻¹ • z) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun z : E ↦ b⁻¹ • z := continuous_const.smul continuous_id
    simpa only [smul_zero] using hc.tendsto 0
  filter_upwards [hlim.eventually hinv] with z hz
  intro x
  have hi := hz x
  simp only [rescaled_derivative hb, smul_zero, rescaled, smul_inv_smul₀ hb.ne',
    smul_eq_zero, inv_ne_zero hb.ne', false_or, map_smul, ← smul_sub] at hi
  simp only [rescaled, inv_inv]
  refine ⟨?_, fun h' ↦ ?_, fun h' ↦ ?_⟩
  · have hh' := congrArg (fun y : E ↦ b • y) hi.1
    simpa only [smul_inv_smul₀ hb.ne'] using hh'
  · rw [hi.2.1 (by rw [h']), smul_inv_smul₀ hb.ne']
  · rw [hi.2.2 h', smul_inv_smul₀ hb.ne']

/-- Every uniformly smooth family of retractions has a uniformly smooth
complementary retraction as a germ. Its differential is the complementary
linear projection at every center. -/
theorem Germ.complement (h : Germ v) (hid : ∀ᶠ z in 𝓝 (0 : E), ∀ x, v x (v x z) = v x z) :
    ∃ k : X → E → E, Germ k ∧
      (∀ x, fderiv ℝ (k x) 0 = ContinuousLinearMap.id ℝ E - fderiv ℝ (v x) 0) ∧
      ∀ᶠ z in 𝓝 (0 : E), ∀ x, v x (k x z) = 0 ∧ (v x z = 0 → k x z = z) := by
  let P := fun x ↦ fderiv ℝ (v x) 0
  let Q := fun x ↦ ContinuousLinearMap.id ℝ E - P x
  have hP (x : X) (z : E) : P x (P x z) = P x z :=
    derivative_projection (h.zero x) (h.derivative x) (hid.mono fun _ hz ↦ hz x) z
  have hQ : Germ (fun x ↦ Q x) := complementary_linear h
  obtain ⟨e, he, hd, hinv⟩ := h.straighten hid
  refine ⟨_, he.comp hQ, fun x ↦ ?_, ?_⟩
  · have he' : HasFDerivAt (e x) (ContinuousLinearMap.id ℝ E) (Q x 0) := by
      rw [map_zero, ← hd]
      exact he.derivative x
    exact ((he'.comp 0 (Q x).hasFDerivAt).congr_fderiv (ContinuousLinearMap.id_comp _)).fderiv
  filter_upwards [hinv, hQ.small hinv] with z hz hq
  intro x
  refine ⟨?_, (hz x).2.2⟩
  have hzero : P x (Q x z) = 0 := by
    simp only [Q, sub_apply, ContinuousLinearMap.id_apply, map_sub, hP, sub_self]
  exact (hq x x).1.trans ((congrArg (e x) hzero).trans (he.zero x))

end SmoothDynamics.RankOne.Coarse
