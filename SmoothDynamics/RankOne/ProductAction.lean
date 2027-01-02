/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HyperbolicCharts
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Uniform product neighborhoods on compact homogeneous spaces

Transitivity gives openness of the orbit maps. Discreteness of
one stabilizer gives local uniqueness of the displacement, also
when the base point moves.
-/

@[expose] public section

open Metric Set Function Filter Topology MulAction

namespace SmoothDynamics.RankOne

variable {G X E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
    [IsPretransitive G X] [SigmaCompactSpace G] [NormedAddCommGroup E]

/-- A uniform displacement bound obtained using open orbit maps. -/
theorem small_group_displacement (X : Type*) [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousSMul G X] [IsPretransitive G X] {U : Set G}
    (hu : U ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist y x < δ → ∃ g ∈ U, g • x = y := by
  have hh : ∀ᶠ z : G × G in 𝓝 (1, 1), z.2 * z.1⁻¹ ∈ U := by
    have h := (continuousAt_snd.mul continuousAt_fst.inv :
      ContinuousAt (fun z : G × G ↦ z.2 * z.1⁻¹) (1, 1))
    exact h.preimage_mem_nhds (by simpa using hu)
  rw [nhds_prod_eq] at hh
  obtain ⟨A, hA, B, hB, he⟩ := mem_prod_iff.mp hh
  let W := interior (A ∩ B)
  have h₁ : (1 : G) ∈ W := mem_interior_iff_mem_nhds.mpr (inter_mem hA hB)
  let C := fun x : X ↦ (fun g : G ↦ g • x) '' W
  have ho (x : X) : IsOpen (C x) := isOpenMap_smul_of_sigmaCompact x W isOpen_interior
  have hc : (univ : Set X) ⊆ ⋃ x, C x :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, 1, h₁, one_smul G x⟩
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz⟩ := h x (mem_univ _)
  obtain ⟨u, hu, rfl⟩ := hz (mem_ball_self hδ)
  obtain ⟨v, hv, rfl⟩ := hz (mem_ball.mpr hxy)
  exact ⟨v * u⁻¹, he (show (u, v) ∈ A ×ˢ B from
    ⟨(interior_subset hu).1, (interior_subset hv).2⟩), by simp [mul_smul]⟩

/-- Product coordinates obtained from a homeomorphic parametrization
of a transitive group. -/
theorem productNeighborhood_of_action {S V : Type*}
    [NormedAddCommGroup S] [NormedAddCommGroup V] (e : S × V ≃ₜ G) (he : e 0 = 1) :
    ProductNeighborhood (fun (x : X) v ↦ e v • x) := by
  refine ⟨fun x ↦ by simp [he], fun _ ↦ Eventually.of_forall fun _ ↦ ?_, ?_⟩
  · exact ((e.continuous.comp continuous_snd).smul continuous_fst).continuousAt
  intro R hR
  have hu : e '' ball (0 : S × V) R ∈ 𝓝 1 := by
    rw [← he]
    exact e.isOpenMap.image_mem_nhds (ball_mem_nhds _ hR)
  obtain ⟨δ, hδ, h⟩ := small_group_displacement X hu
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hy⟩ := h x y hxy
  rw [mem_ball, dist_zero_right] at hv
  exact ⟨v, hv.le, hy⟩

/-- If the stabilizer at one point is discrete, there are no small
nonidentity stabilizers anywhere on the compact homogeneous space. -/
theorem no_small_stabilizers (x₀ : X)
    (h₀ : ∀ᶠ g : G in 𝓝 1, g • x₀ = x₀ → g = 1) :
    ∀ᶠ g : G in 𝓝 1, ∀ x : X, g • x = x → g = 1 := by
  apply compact_fiber_eventually
  intro x
  obtain ⟨u, rfl⟩ := MulAction.exists_smul_eq G x₀ x
  have he : ∀ᶠ z in 𝓝 (u, (1 : G)), (z.1⁻¹ * z.2 * z.1) • x₀ = x₀ →
      z.1⁻¹ * z.2 * z.1 = 1 := by
    have hc : ContinuousAt (fun z : G × G ↦ z.1⁻¹ * z.2 * z.1) (u, 1) :=
      (continuousAt_fst.inv.mul continuousAt_snd).mul continuousAt_fst
    exact (show Tendsto (fun z : G × G ↦ z.1⁻¹ * z.2 * z.1) (𝓝 (u, 1)) (𝓝 1) by
      simpa using hc.tendsto).eventually h₀
  rw [nhds_prod_eq] at he ⊢
  obtain ⟨A, hA, B, hB, hs⟩ := mem_prod_iff.mp he
  have hU := (isOpenMap_smul_of_sigmaCompact (G := G) x₀).image_mem_nhds hA
  refine mem_of_superset (prod_mem_prod hU hB) ?_
  rintro ⟨y, g⟩ ⟨⟨v, hv, rfl⟩, hg⟩ h
  have heq : v⁻¹ * g * v = 1 := hs (show (v, g) ∈ A ×ˢ B from ⟨hv, hg⟩)
    (by change (v⁻¹ * g * v) • x₀ = x₀; rw [mul_smul, mul_smul, h, inv_smul_smul])
  simpa [mul_assoc] using congrArg (fun a ↦ v * a * v⁻¹) heq

/-- Local injectivity of the product parameter is uniform in the base point. -/
theorem uniform_action_injective (x₀ : X) (e : E ≃ₜ G) (he : e 0 = 1)
    (h₀ : ∀ᶠ g : G in 𝓝 1, g • x₀ = x₀ → g = 1) :
    ∀ᶠ z : E × E in 𝓝 (0, 0), ∀ x : X, e z.1 • x = e z.2 • x ↔ z.1 = z.2 := by
  have h : ContinuousAt (fun z : E × E ↦ (e z.2)⁻¹ * e z.1) (0, 0) :=
    (e.continuous.continuousAt.comp continuousAt_snd).inv.mul
      (e.continuous.continuousAt.comp continuousAt_fst)
  have ht : Tendsto (fun z : E × E ↦ (e z.2)⁻¹ * e z.1) (𝓝 (0, 0)) (𝓝 1) := by
    simpa [he] using h.tendsto
  filter_upwards [ht.eventually (no_small_stabilizers x₀ h₀)] with z hz x
  constructor
  · intro hu
    have hfix := hz x (by rw [mul_smul, hu, inv_smul_smul])
    exact e.injective (inv_mul_eq_one.mp hfix).symm
  · intro heq
    rw [heq]

end SmoothDynamics.RankOne
