/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SmoothAverage
public import SmoothDynamics.RankOne.UniformSmoothness
import all SmoothDynamics.RankOne.JointDerivatives
import SmoothDynamics.RankOne.JetTaylor
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Choose

/-!
# Extending a uniformly smooth family near one parameter

Joint continuity of the values and uniform spatial derivative bounds
suffice. Retract both variables into smaller neighborhoods and apply
the uniform estimates for joint continuity of all spatial derivatives.
The extension agrees with the given family near the chosen pair of points.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {ι : Type*} [TopologicalSpace ι] {E F P : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem local_identity {x : E} {U : Set E} (hu : U ∈ 𝓝 x) :
    ∃ f : E → E, ContDiff ℝ ∞ f ∧ (∀ y, f y ∈ U) ∧ f =ᶠ[𝓝 x] id := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hu
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f (y : E) := x + b y • (y - x)
  refine ⟨f, contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const)), ?_, ?_⟩
  · intro y
    apply hsub
    by_cases hy : b y = 0
    · simpa [f, hy] using mem_ball_self (x := x) hr
    have hb : y ∈ ball x r := by
      change y ∈ ball x b.rOut
      rw [← b.support_eq]
      exact hy
    rw [mem_ball, dist_eq_norm] at hb
    rw [mem_ball, dist_eq_norm]
    simp only [f, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hb
  filter_upwards [ball_mem_nhds x b.rIn_pos] with y hy
  simp [f, b.one_of_mem_closedBall (ball_subset_closedBall hy)]

private theorem parameter_retraction (e : ι ≃ₜ P) {i : ι} {U : Set ι} (hu : U ∈ 𝓝 i) :
    ∃ g : ι → ι, Continuous g ∧ (∀ j, g j ∈ U) ∧ g =ᶠ[𝓝 i] id := by
  have h : e.symm ⁻¹' U ∈ 𝓝 (e i) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [e.symm_apply_apply])
  obtain ⟨f, hf, hm, he⟩ := local_identity h
  refine ⟨e.symm ∘ f ∘ e, e.symm.continuous.comp (hf.continuous.comp e.continuous),
    fun j ↦ hm (e j), ?_⟩
  filter_upwards [(e.continuous.tendsto i).eventually he] with j hj
  exact (congrArg e.symm hj).trans (e.symm_apply_apply j)

private theorem smoothSlices_comp {g : ι → E → F} {r : ℝ} {τ : E → E}
    (hτ : ContDiff ℝ ∞ τ) (hm : ∀ x, τ x ∈ ball (0 : E) r)
    (hd : ∀ i, ∀ y ∈ ball (0 : E) r, ContDiffAt ℝ ∞ (g i) y)
    (hb : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ i, ∀ y ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ k (g i) y‖ ≤ C)
    (hc : Continuous (fun p : ι × E ↦ g p.1 (τ p.2))) :
    SmoothSlices (fun i ↦ g i ∘ τ) := by
  have h (i : ι) (x : E) : ContDiffAt ℝ ∞ (g i ∘ τ) x :=
    (hd i _ (hm x)).comp x hτ.contDiffAt
  refine ⟨fun i ↦ contDiff_iff_contDiffAt.mpr (h i), fun k ↦ ?_⟩
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, i⟩
  have h' : ContinuousAt (fun p : ι × E ↦ iteratedFDeriv ℝ k (g p.1 ∘ τ) p.2) (i, x) := by
    refine joint_all (f := fun i ↦ g i ∘ τ) isOpen_ball (fun i z _ ↦ h i z)
      (fun _ _ _ ↦ hc.continuousAt) ?_ i x (mem_ball_self zero_lt_one) k
    obtain ⟨B, _, hB⟩ := compact_derivative_bounds (isCompact_closedBall x 1)
      (g := τ) (fun _ _ ↦ hτ.contDiffAt)
    choose A ha hA using hb
    intro n
    let C := ∑ p : OrderedFinpartition n, A p.length * ∏ j, B (p.partSize j)
    refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun j y hy ↦ ?_⟩
    refine (chain_rule_norm_sum n (hd j _ (hm y)) hτ.contDiffAt).trans
      (le_max_of_le_right (Finset.sum_le_sum ?_))
    intro p _
    apply mul_le_mul (hA _ _ _ (hm y)) _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (ha _).le
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
      hB _ _ (ball_subset_closedBall hy)
  exact h'.comp (x := (x, i)) (f := Prod.swap) continuous_swap.continuousAt

/-- Extend a local family. The common translated coordinate ball is
part of the uniform bounds. Dependence on the parameter need only be
continuous before these bounds are used. -/
theorem smoothSlices_of_uniform_germ (e : ι ≃ₜ P) {f : ι → E → F} {i : ι} {x : E}
    (hc : ∀ᶠ p in 𝓝 (i, x), ContinuousAt (uncurry f) p)
    {W : Set ι} (hw : W ∈ 𝓝 i)
    (hu : UniformlySmooth (fun j : W ↦ fun t : E ↦ f j (x + t))) :
    ∃ S : ι → E → F, SmoothSlices S ∧ ∀ᶠ p in 𝓝 (i, x), S p.1 p.2 = f p.1 p.2 := by
  rw [nhds_prod_eq] at hc
  obtain ⟨U, hU, V, hV, h⟩ := Filter.mem_prod_iff.mp hc
  obtain ⟨σ, hσ, hs, hi⟩ := parameter_retraction e (inter_mem hw hU)
  let g (j : ι) (t : E) := f (σ j) (x + t)
  have hg : UniformlySmooth g := hu.reindex (fun j ↦ ⟨σ j, (hs j).1⟩)
  obtain ⟨r, hr, hd, hb⟩ := hg.bounds
  obtain ⟨b, h₁, hm, h₂⟩ := local_identity (inter_mem hV (ball_mem_nhds x hr))
  let τ (y : E) := b y - x
  have hτ : ContDiff ℝ ∞ τ := h₁.sub contDiff_const
  have ht (y : E) : τ y ∈ ball (0 : E) r := by
    simpa only [τ, mem_ball, dist_eq_norm, sub_zero] using (hm y).2
  have hgc : Continuous (fun p : ι × E ↦ g p.1 (τ p.2)) := by
    have hl : Continuous (fun p : ι × E ↦ f (σ p.1) (b p.2)) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      have h' : ContinuousAt (uncurry f) (σ p.1, b p.2) :=
        h (show (σ p.1, b p.2) ∈ U ×ˢ V from ⟨(hs p.1).2, (hm p.2).1⟩)
      exact h'.comp (f := fun p : ι × E ↦ (σ p.1, b p.2))
        ((hσ.comp continuous_fst).prodMk (h₁.continuous.comp continuous_snd)).continuousAt
    simpa only [g, τ, add_sub_cancel] using hl
  refine ⟨fun j ↦ g j ∘ τ, smoothSlices_comp hτ ht hd hb hgc, ?_⟩
  have ha : Tendsto (Prod.fst : ι × E → ι) (𝓝 (i, x)) (𝓝 i) := continuous_fst.tendsto _
  have hd' : Tendsto (Prod.snd : ι × E → E) (𝓝 (i, x)) (𝓝 x) := continuous_snd.tendsto _
  filter_upwards [ha.eventually hi, hd'.eventually h₂] with p hp hp'
  simp [g, τ, show σ p.1 = p.1 from hp, show b p.2 = p.2 from hp']

end SmoothDynamics.RankOne
