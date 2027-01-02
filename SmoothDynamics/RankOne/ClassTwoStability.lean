/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.TranslationPerturbation
public import SmoothDynamics.RankOne.LogProduct
import all SmoothDynamics.RankOne.MarkedModel

/-!
# Stability in adapted exponential coordinates

In nilpotency class at most two the recentering product is polynomial.
The bracket is transferred to the normed model by the chosen linear
coordinates. No norm compatibility with the Lie bracket is needed.
-/

@[expose] public section

open Metric Function Filter Topology MulAction
open scoped ContDiff

namespace SmoothDynamics.RankOne

open HomogeneousSpace

variable {G : Type*} [Group G] [TopologicalSpace G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two applications of the same chart multiplication suffice for the
change of center in any nilpotency class. -/
theorem HomogeneousSpace.SmoothLogProduct.recenter {e : E ≃ₜ G} (h : SmoothLogProduct e)
    (he : ∀ v, e (-v) = (e v)⁻¹) : ContDiff ℝ ∞ (recenteredProduct e) := by
  unfold SmoothLogProduct at h
  convert (h.comp ((h.comp contDiff_fst).prodMk contDiff_snd.neg)) using 1
  funext z
  simp only [comp_apply, e.apply_symm_apply, recenteredProduct, he]

variable {X T : Type*} {S V : Type} [MetricSpace X] [MulAction G X] [TopologicalSpace T]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : S × V ≃ₜ G} {A : BlockModel S V} {f : T → X ≃ₜ X} {a : T}

namespace TranslationPerturbation

/-- Construct the translation charts directly from the class-two group
law and the displacement of the family from its reference member. -/
def of_twoStep [FiniteDimensional ℝ S] [FiniteDimensional ℝ V]
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L] {expG : L ≃ₜ G}
    (B : RightTranslations.TwoStep (⇑expG)) (J : (S × V) ≃L[ℝ] L)
    (hm : ∀ x v, f a (expG (J v) • x) = expG (J (A.linear v)) • f a x)
    (d : T → X → S × V) (h₀ : ∀ x, d a x = 0)
    (ht : ∀ᶠ t in 𝓝 a, ∀ x, f t x = expG (J (d t x)) • f a x)
    (hr : ∀ x, FamilyC1 (fun b : X × T ↦ fun v ↦ d b.2 (expG (J v) • b.1)) (x, a)) :
    TranslationPerturbation (exponentialChart expG J) A f a where
  zero := by change expG (J 0) = 1; rw [map_zero, B.laws.zero]
  product := by
    apply ContDiff.of_le _ (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    apply (smoothLogProduct_twoStep expG J B).recenter
    intro v
    change expG (J (-v)) = (expG (J v))⁻¹
    rw [map_neg, B.laws.inv]
  model := hm
  d := d
  reference := h₀
  translate := ht
  regular := hr

omit [MetricSpace X] in
theorem stabilizer_isolated (x₀ : X) [DiscreteTopology (stabilizer G x₀)] :
    ∀ᶠ g : G in 𝓝 1, g • x₀ = x₀ → g = 1 :=
  isolated_in_discrete (S := (stabilizer G x₀ : Set G)) (stabilizer G x₀).one_mem

variable [IsTopologicalGroup G] [SigmaCompactSpace G] [CompactSpace X]
    [ContinuousSMul G X] [IsPretransitive G X]

/-- Discreteness is needed only at one point of the homogeneous space. -/
noncomputable def charts_of_discrete (D : TranslationPerturbation e A f a)
    (x₀ : X) [DiscreteTopology (stabilizer G x₀)] :
    HyperbolicCharts (fun x v ↦ e v • x) A f a :=
  D.charts x₀ (stabilizer_isolated x₀)

end TranslationPerturbation

end SmoothDynamics.RankOne
