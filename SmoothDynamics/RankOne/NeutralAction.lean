/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SmoothAverage
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smoothness of changes of origin by right Haar averaging

A group acts continuously on a plaque. Each action map is smooth and all
its spatial derivatives depend continuously on the group element. In a
global group chart with smooth division, the action is jointly smooth.
The proof moves the group parameter to a compactly supported bump, then
undoes the average by the inverse function theorem.
-/

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff Topology Pointwise

namespace SmoothDynamics.RankOne

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
    {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compactly supported continuous probability density. -/
structure AverageKernel (μ : Measure G) (κ : G → ℝ) : Prop where
  /-- Continuity on the group. -/
  continuous : Continuous κ
  /-- Compact support permits differentiation under the integral. -/
  compact : HasCompactSupport κ
  /-- Nonnegativity preserves a common error bound. -/
  nonneg : ∀ g, 0 ≤ κ g
  /-- Total mass one. -/
  mass : ∫ g, κ g ∂μ = 1

variable [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ] {κ : G → ℝ}

/-- The average cannot move farther from a fixed value than the values
on the support do. This will be applied to the derivative at one point. -/
theorem AverageKernel.norm_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (h : AverageKernel μ κ) {A : G → V} (hA : Continuous A)
    {b : V} {ε : ℝ} (hb : ∀ g, κ g ≠ 0 → ‖A g - b‖ ≤ ε) :
    ‖(∫ g, κ g • A g ∂μ) - b‖ ≤ ε := by
  have h₁ := h.continuous.integrable_of_hasCompactSupport (μ := μ) h.compact
  have h₂ : Integrable (fun g ↦ κ g • A g) μ :=
    (h.continuous.smul hA).integrable_of_hasCompactSupport
      (h.compact.smul_right (f' := A))
  have h₃ : Integrable (fun g ↦ κ g • b) μ := h₁.smul_const b
  have he : (∫ g, κ g • A g - κ g • b ∂μ) = (∫ g, κ g • A g ∂μ) - b := by
    rw [integral_sub h₂ h₃, integral_smul_const, h.mass, one_smul]
  rw [← he]
  refine (norm_integral_le_of_norm_le (h₁.mul_const ε) (Eventually.of_forall ?_)).trans_eq ?_
  · intro g
    by_cases hg : κ g = 0
    · simp [hg]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (h.nonneg g)]
    exact mul_le_mul_of_nonneg_left (hb g hg) (h.nonneg g)
  · rw [integral_mul_const, h.mass, one_mul]

/-- Shrink a bump in the coordinate space, pull it back and normalize
using the actual measure on the group. No Jacobian formula is needed. -/
theorem exists_average_kernel [μ.IsOpenPosMeasure] [FiniteDimensional ℝ P]
    (e : G ≃ₜ P) {a : G} {U : Set G} (hU : U ∈ 𝓝 a) :
    ∃ κ : G → ℝ, AverageKernel μ κ ∧ ContDiff ℝ ∞ (κ ∘ e.symm) ∧ Function.support κ ⊆ U := by
  have hu : e.symm ⁻¹' U ∈ 𝓝 (e a) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [e.symm_apply_apply])
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hu
  let b : ContDiffBump (e a) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let k := (b : P → ℝ) ∘ e
  have hc : Continuous k := b.continuous.comp e.continuous
  have hs : HasCompactSupport k := b.hasCompactSupport.comp_homeomorph e
  have h₀ : k a ≠ 0 := by
    rw [show k a = 1 from b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
    exact one_ne_zero
  let c := ∫ g, k g ∂μ
  have hpos : 0 < c := integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport hs) (fun _ ↦ b.nonneg) h₀
  refine ⟨fun g ↦ k g / c,
    ⟨hc.div_const c, ?_, fun _ ↦ div_nonneg b.nonneg hpos.le, ?_⟩, ?_, ?_⟩
  · simp only [div_eq_mul_inv]
    exact hs.mul_right (f' := fun _ ↦ c⁻¹)
  · rw [integral_div]
    exact div_self hpos.ne'
  · have he : k ∘ e.symm = (b : P → ℝ) := by
      funext x
      simp only [k, Function.comp_apply, e.apply_symm_apply]
    change ContDiff ℝ ∞ (fun x ↦ (k ∘ e.symm) x / c)
    rw [he]
    exact b.contDiff.div_const c
  · intro g hg
    have hg' : e g ∈ Function.support (b : P → ℝ) := by
      intro hz
      exact hg (by change k g / c = 0; rw [show k g = 0 from hz, zero_div])
    rw [b.support_eq] at hg'
    simpa only [mem_preimage, e.symm_apply_apply] using hb hg'

variable [Group G]

omit [TopologicalSpace G] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ] in
/-- Right invariance puts the entire moving parameter on the weight. -/
theorem right_average_identity [MeasurableMul G] [μ.IsMulRightInvariant]
    (S : G → E → E) (κ : G → ℝ) (u : G) (x : E)
    (hmul : ∀ g, κ g ≠ 0 → S g (S u x) = S (g * u) x) :
    (∫ g, κ g • S g (S u x) ∂μ) = ∫ g, κ (g * u⁻¹) • S g x ∂μ := by
  have h := integral_mul_right_eq_self (μ := μ) (fun g ↦ κ (g * u⁻¹) • S g x) u
  simp only [mul_inv_cancel_right] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine Eventually.of_forall fun g ↦ ?_
  by_cases hg : κ g = 0
  · simp [hg]
  exact congrArg (fun y ↦ κ g • y) (hmul g hg)

variable [T2Space G] [IsTopologicalGroup G] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

/-- The shifted average is smooth in both variables. The bump may
move out of its original support but stays in a compact set locally. -/
theorem smooth_shifted_average (e : G ≃ₜ P)
    (hdiv : ContDiff ℝ ∞ (fun p : P × P ↦ e (e.symm p.1 * (e.symm p.2)⁻¹)))
    (hκ : AverageKernel μ κ) (hc : ContDiff ℝ ∞ (κ ∘ e.symm))
    {S : G → E → E} (hs : SmoothSlices S) :
    ContDiff ℝ ∞ (fun z : P × E ↦ ∫ g, κ (g * (e.symm z.1)⁻¹) • S g z.2 ∂μ) := by
  let := FiniteDimensional.proper ℝ P
  have h₁ : SmoothSlices (fun (v u : P) ↦ κ (e.symm v * (e.symm u)⁻¹)) := by
    apply SmoothSlices.of_contDiff
    have h := (hc.comp hdiv).comp
      (contDiff_snd.prodMk contDiff_fst : ContDiff ℝ ∞ (fun p : P × P ↦ (p.2, p.1)))
    simpa only [Function.comp_def, e.symm_apply_apply] using h
  have h₂ : SmoothSlices (fun g (u : P) ↦ κ (g * (e.symm u)⁻¹)) := by
    simpa only [e.symm_apply_apply] using h₁.reindex e.continuous
  apply (hs.weighted h₂).contDiff_integral_of_local_support μ
  intro z
  have hK : IsCompact (tsupport κ) := hκ.compact
  refine ⟨tsupport κ * (e.symm '' closedBall z.1 1),
    hK.mul ((isCompact_closedBall z.1 1).image e.symm.continuous), ?_⟩
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (closedBall_mem_nhds z.1 zero_lt_one)] with y hy
  intro g hg
  have hn : g * (e.symm y.1)⁻¹ ∉ tsupport κ := by
    intro hv
    exact hg ⟨_, hv, _, ⟨_, hy, rfl⟩, inv_mul_cancel_right _ _⟩
  rw [image_eq_zero_of_notMem_tsupport hn, zero_smul]

/-- A local smooth coordinate map with invertible derivative detects
smoothness of a continuous germ by postcomposition. -/
theorem smooth_of_smooth_postcomposition {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V → E} {Z : E → E} {x : V} (hc : ContinuousAt B x)
    (hz : ContDiffAt ℝ ∞ Z (B x)) (hi : (fderiv ℝ Z (B x)).IsInvertible)
    (h : ContDiffAt ℝ ∞ (Z ∘ B) x) : ContDiffAt ℝ ∞ B x := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨L, hL⟩ := hi
  have hd : HasFDerivAt Z L.toContinuousLinearMap (B x) := by
    rw [hL]
    exact (hz.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ((hz.to_localInverse hd hn).comp x h).congr_of_eventuallyEq ?_
  filter_upwards [hc.tendsto.eventually (hz.hasStrictFDerivAt hd hn).eventually_left_inverse]
    with y hy using hy.symm

variable [μ.IsOpenPosMeasure]

omit [IsTopologicalGroup G] in
/-- At a given point the spatial derivatives of maps near the identity
are close to the identity. Select the averaging kernel there, so the
derivative of the averaged coordinates is invertible. -/
theorem exists_invertible_average (e : G ≃ₜ P) {S : G → E → E}
    (hs : SmoothSlices S) (x : E) (h₁ : S 1 =ᶠ[𝓝 x] id) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ κ : G → ℝ, AverageKernel μ κ ∧ ContDiff ℝ ∞ (κ ∘ e.symm) ∧ Function.support κ ⊆ U ∧
      (fderiv ℝ (fun y ↦ ∫ g, κ g • S g y ∂μ) x).IsInvertible := by
  let := FiniteDimensional.completeSpace ℝ E
  let A := fun g ↦ fderiv ℝ (S g) x
  have hA : Continuous A := hs.deriv.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : (A 1).IsInvertible := by
    change (fderiv ℝ (S 1) x).IsInvertible
    rw [h₁.fderiv_eq, fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi.eventually_nhds
  have hu : A ⁻¹' closedBall (A 1) ε ∈ 𝓝 (1 : G) :=
    hA.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hε)
  obtain ⟨k, hk, hc, hK⟩ := exists_average_kernel (μ := μ) e (inter_mem hU hu)
  refine ⟨k, hk, hc, fun _ h ↦ (hK h).1, ?_⟩
  rw [(hs.hasFDerivAt_weighted_integral μ hk.continuous hk.compact x).fderiv]
  apply hb
  rw [mem_closedBall, dist_eq_norm]
  apply hk.norm_sub_le hA
  intro g hg
  exact (dist_eq_norm (A g) (A 1)) ▸ (mem_closedBall.mp (hK hg).2)

/-- For a local action the composition law is required only near
the identity and the specified input. The slices are given by smooth
extensions in the spatial coordinates. -/
theorem smooth_local_neutral_action (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [MeasurableMul G] [μ.IsMulRightInvariant] (e : G ≃ₜ P)
    (hdiv : ContDiff ℝ ∞ (fun p : P × P ↦ e (e.symm p.1 * (e.symm p.2)⁻¹)))
    (S : G → E → E) (hs : SmoothSlices S) (z : P × E)
    (h₁ : S 1 =ᶠ[𝓝 (S (e.symm z.1) z.2)] id)
    (hmul : ∀ᶠ p : G × P × E in 𝓝 (1, z),
      S p.1 (S (e.symm p.2.1) p.2.2) = S (p.1 * e.symm p.2.1) p.2.2) :
    ContDiffAt ℝ ∞ (fun p : P × E ↦ S (e.symm p.1) p.2) z := by
  rw [nhds_prod_eq] at hmul
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hmul
  let B := fun p : P × E ↦ S (e.symm p.1) p.2
  have hb : Continuous B :=
    hs.continuous.comp (continuous_snd.prodMk (e.symm.continuous.comp continuous_fst))
  obtain ⟨k, hk, hc, hK, hi⟩ := exists_invertible_average (μ := μ) e hs (B z) h₁ hU
  let Z := fun y ↦ ∫ g, k g • S g y ∂μ
  have hz : ContDiff ℝ ∞ Z := by
    apply (hs.weight hk.continuous).contDiff_integral_of_local_support μ
    intro x
    exact ⟨tsupport k, hk.compact, Eventually.of_forall fun _ g hg ↦ by
      rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]⟩
  refine smooth_of_smooth_postcomposition hb.continuousAt hz.contDiffAt hi ?_
  refine (smooth_shifted_average e hdiv hk hc hs).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hV] with p hp
  exact right_average_identity S k (e.symm p.1) p.2 fun g hg ↦ hUV
    (show (g, p) ∈ U ×ˢ V from ⟨hK hg, hp⟩)

/-- Joint smoothness of an action on a neutral plaque in global group
coordinates. Each spatial derivative is assumed continuous in the
group element and the point. Parameter derivatives are conclusions. -/
theorem smooth_neutral_action (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [MeasurableMul G] [μ.IsMulRightInvariant] (e : G ≃ₜ P)
    (hdiv : ContDiff ℝ ∞ (fun p : P × P ↦ e (e.symm p.1 * (e.symm p.2)⁻¹)))
    (S : G → E → E) (hs : SmoothSlices S) (h₁ : S 1 = id)
    (hmul : ∀ g u x, S g (S u x) = S (g * u) x) :
    ContDiff ℝ ∞ (fun p : P × E ↦ S (e.symm p.1) p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact smooth_local_neutral_action μ e hdiv S hs z (by rw [h₁])
    (Eventually.of_forall fun _ ↦ hmul _ _ _)

end SmoothDynamics.RankOne
