/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.FamilyC1
public import SmoothDynamics.RankOne.ProductAction

/-!
# Perturbations by small displacements on homogeneous spaces

Write the perturbed image of each point as a small translation of
the model image. Recenter the perturbed map at a second parameter
by a group product. In the left action convention the new displacement
is the product of the perturbation, the linearized displacement and the
inverse of the change of center, in that order.
-/

@[expose] public section

open Metric Set Function Filter Topology MulAction
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {G X T E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The three-term product in the chosen parametrization of the group. -/
noncomputable def recenteredProduct (e : E ≃ₜ G) (z : (E × E) × E) : E :=
  e.symm (e z.1.1 * e z.1.2 * (e z.2)⁻¹)

variable [MetricSpace X] [MulAction G X] [TopologicalSpace T]
    {S V : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The ordinary perturbation data in exponential coordinates.
Only the first spatial derivative of the displacement is used. -/
structure TranslationPerturbation (e : S × V ≃ₜ G) (A : BlockModel S V)
    (f : T → X ≃ₜ X) (a : T) where
  zero : e 0 = 1
  product : ContDiff ℝ 1 (recenteredProduct e)
  model : ∀ x v, f a (e v • x) = e (A.linear v) • f a x
  d : T → X → S × V
  reference : ∀ x, d a x = 0
  translate : ∀ᶠ t in 𝓝 a, ∀ x, f t x = e (d t x) • f a x
  regular : ∀ x, FamilyC1 (fun b : X × T ↦ fun v ↦ d b.2 (e v • b.1)) (x, a)

namespace TranslationPerturbation

variable {e : S × V ≃ₜ G} {A : BlockModel S V} {f : T → X ≃ₜ X} {a : T}
    (D : TranslationPerturbation e A f a)

noncomputable def expr (t : T × T) (x : X) (v : S × V) : S × V :=
  recenteredProduct e ((D.d t.2 (e v • x), A.linear v), D.d t.1 x)

theorem expr_reference (x : X) : D.expr (a, a) x = A.linear := by
  funext v
  simp [expr, recenteredProduct, D.reference, D.zero]

theorem family (x : X) :
    FamilyC1 (fun z : X × (T × T) ↦ D.expr z.2 z.1) (x, a, a) := by
  have h₁ := (D.regular x).reindex (b := (x, a, a))
    (continuous_fst.prodMk continuous_snd.snd) rfl
  have h₂ := (D.regular x).reindex (b := (x, a, a))
    (continuous_fst.prodMk continuous_snd.fst) rfl
  have hc : FamilyC1 (fun z : X × (T × T) ↦ fun _ : S × V ↦ D.d z.2.1 z.1) (x, a, a) := by
    simpa only [D.zero, one_smul] using h₂.at_zero
  exact ((h₁.prod (FamilyC1.linear A.linear)).prod hc).map D.product

/-- The displacement equation in a moving target chart. -/
theorem expr_map {s t : T} (hs : ∀ x, f s x = e (D.d s x) • f a x)
    (ht : ∀ x, f t x = e (D.d t x) • f a x) (x : X) (v : S × V) :
    f t (e v • x) = e (D.expr (s, t) x v) • f s x := by
  rw [ht, hs, D.model]
  unfold expr recenteredProduct
  rw [e.apply_symm_apply]
  simp [smul_smul, mul_assoc]

theorem continuous_expr (x : X) :
    ∀ᶠ z in 𝓝 (x, (a, a), (0 : S × V)),
      ContinuousAt (fun b : X × (T × T) × (S × V) ↦ D.expr b.2.1 b.1 b.2.2) z := by
  let j (z : X × (T × T) × (S × V)) := ((z.1, z.2.1), z.2.2)
  have hj : Continuous j :=
    (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have ht : Tendsto j (𝓝 (x, (a, a), 0)) (𝓝 ((x, a, a), 0)) := hj.continuousAt
  exact (ht.eventually (D.family x).values).mono fun z hz ↦
    hz.comp (x := z) (f := j) hj.continuousAt

variable [IsTopologicalGroup G] [SigmaCompactSpace G] [CompactSpace X]
    [ContinuousSMul G X] [IsPretransitive G X]

theorem chart_identity (x₀ : X)
    (h₀ : ∀ᶠ g : G in 𝓝 1, g • x₀ = x₀ → g = 1) (x : X) :
    ∀ᶠ z in 𝓝 (x, (a, a), (0 : (S × V) × (S × V))),
      f z.2.1.2 (e z.2.2.1 • z.1) = e z.2.2.2 • f z.2.1.1 z.1 ↔
        D.expr z.2.1 z.1 z.2.2.1 = z.2.2.2 := by
  let j := fun z : X × (T × T) × ((S × V) × (S × V)) ↦ (z.1, z.2.1, z.2.2.1)
  let b := (x, (a, a), (0 : (S × V) × (S × V)))
  have hj : Continuous j :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)
  have hc : ContinuousAt (fun z : X × (T × T) × ((S × V) × (S × V)) ↦
      (D.expr z.2.1 z.1 z.2.2.1, z.2.2.2)) b :=
    ((D.continuous_expr x).self_of_nhds.comp (f := j) (x := b) hj.continuousAt).prodMk
      continuous_snd.snd.snd.continuousAt
  have ht : Tendsto (fun z : X × (T × T) × ((S × V) × (S × V)) ↦
      (D.expr z.2.1 z.1 z.2.2.1, z.2.2.2)) (𝓝 b) (𝓝 (0, 0)) := by
    simpa only [b, D.expr_reference, Prod.fst_zero, Prod.snd_zero, map_zero] using hc.tendsto
  have h₁ := (continuous_snd.fst.fst.continuousAt (x := b)).eventually D.translate
  have h₂ := (continuous_snd.fst.snd.continuousAt (x := b)).eventually D.translate
  filter_upwards [h₁, h₂, ht.eventually (uniform_action_injective x₀ e D.zero h₀)] with z hs ht hz
  rw [D.expr_map hs ht]
  exact hz _

/-- Translate a perturbation of the homogeneous model into the chart
hypotheses of the structural stability argument. -/
noncomputable def charts (x₀ : X)
    (h₀ : ∀ᶠ g : G in 𝓝 1, g • x₀ = x₀ → g = 1) :
    HyperbolicCharts (fun x v ↦ e v • x) A f a where
  neighborhood := productNeighborhood_of_action e D.zero
  Q := D.expr
  center := fun x ↦ by rw [D.expr_reference, map_zero]
  linear := fun x ↦ by rw [D.expr_reference, ContinuousLinearMap.fderiv]
  continuous := D.continuous_expr
  differentiable := by
    intro x
    let j (z : X × (T × T) × (S × V)) := ((z.1, z.2.1), z.2.2)
    have hj : Continuous j :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    have ht : Tendsto j (𝓝 (x, (a, a), 0)) (𝓝 ((x, a, a), 0)) := hj.continuousAt
    exact ht.eventually (D.family x).diff
  derivative := by
    intro x
    let j (z : X × (T × T) × (S × V)) := ((z.1, z.2.1), z.2.2)
    have hj : Continuous j :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    exact (D.family x).derivative.comp (f := j) (x := (x, (a, a), 0)) hj.continuousAt
  chart := D.chart_identity x₀ h₀

include D in
/-- Uniformly small conjugacies for small translation perturbations. -/
theorem conjugate [CompleteSpace S] [CompleteSpace V] (x₀ : X)
    (h₀ : ∀ᶠ g : G in 𝓝 1, g • x₀ = x₀ → g = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 a, ∃ c : X ≃ₜ X, Semiconj c (f a) (f t) ∧ ∀ x, dist (c x) x < δ :=
  (D.charts x₀ h₀).conjugate hδ

end TranslationPerturbation

end SmoothDynamics.RankOne
