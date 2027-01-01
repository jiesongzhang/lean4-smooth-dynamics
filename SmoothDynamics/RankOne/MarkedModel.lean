/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.AnosovExpansive
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The reverse implication for marked lattice quotients

We use left cosets in Lean. In the right-coset convention of the paper
one passes to this model by inversion. The lattice need not be normal.
The only use of discreteness is to separate the identity locally.

The multiplicative theorem takes exponential coordinates and their
naturality as input. For a torus the additive theorem uses the ordinary
quotient by the lattice, with no separate coordinate assumptions.
-/

@[expose] public section

open Bundle Function Set Topology Filter
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne

private theorem isolated_in_discrete {X : Type*} [TopologicalSpace X]
    {S : Set X} [DiscreteTopology S] {a : X} (ha : a ∈ S) :
    ∀ᶠ y in 𝓝 a, y ∈ S → y = a := by
  obtain ⟨U, ho, hu⟩ := isOpen_induced_iff.mp (isOpen_discrete ({⟨a, ha⟩} : Set S))
  have hm : a ∈ U := by
    change (⟨a, ha⟩ : S) ∈ Subtype.val ⁻¹' U
    rw [hu]
    exact mem_singleton _
  filter_upwards [ho.mem_nhds hm] with y hy
  intro hs
  have hy' : (⟨y, hs⟩ : S) ∈ Subtype.val ⁻¹' U := hy
  rw [hu] at hy'
  exact congrArg Subtype.val (mem_singleton_iff.mp hy')

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace G] [Group G]

omit [NormedSpace ℝ V] in
/-- Exponential coordinates descend to a map separating the origin
locally, including on a quotient by a nonnormal subgroup. -/
theorem quotient_separates_zero (Γ : Subgroup G) [DiscreteTopology Γ]
    (e : V ≃ₜ G) (he : e 0 = 1) :
    ∀ᶠ v in 𝓝 (0 : V), (QuotientGroup.mk (e v) : G ⧸ Γ) = QuotientGroup.mk (e 0) → v = 0 := by
  have ht : Tendsto e (𝓝 0) (𝓝 1) := he ▸ e.continuous.tendsto 0
  filter_upwards [ht.eventually (isolated_in_discrete (S := (Γ : Set G)) Γ.one_mem)] with v hv
  intro h
  have hm := QuotientGroup.eq.mp h.symm
  rw [he, inv_one, one_mul] at hm
  exact e.injective ((hv hm).trans he.symm)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {g : M ≃ₘ⟮I, I⟯ M}

/-- An Anosov element in a marked realization of a lattice quotient
has hyperbolic linear model. -/
theorem IsAnosov.lattice_model (ha : IsAnosov I g)
    (Γ : Subgroup G) [DiscreteTopology Γ] (h : (G ⧸ Γ) ≃ₜ M)
    (e : V ≃ₜ G) (he : e 0 = 1) {B : Module.End ℝ V} {T : G → G}
    (hn : Semiconj e B T)
    (hm : ∀ y, h (QuotientGroup.mk (T y)) = g (h (QuotientGroup.mk y)))
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (B.baseChange ℂ) μ) : ‖μ‖ ≠ 1 := by
  refine ha.model_hyperbolic (ψ := h ∘ QuotientGroup.mk ∘ e) ?_ ?_ ?_ hμ
  · exact (h.continuous.comp (QuotientGroup.continuous_mk.comp e.continuous)).continuousAt
  · filter_upwards [quotient_separates_zero Γ e he] with y hy
    exact fun eq ↦ hy (h.injective eq)
  · intro v
    simp only [comp_apply, hn v]
    exact hm _


/-- In particular the reverse implication holds on a torus, for
every element of the original lattice of acting parameters. -/
theorem IsAnosov.toral_model (ha : IsAnosov I g)
    (Γ : AddSubgroup V) [DiscreteTopology Γ] (h : (V ⧸ Γ) ≃ₜ M)
    {B : Module.End ℝ V}
    (hm : ∀ v, h (QuotientAddGroup.mk (B v)) = g (h (QuotientAddGroup.mk v)))
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (B.baseChange ℂ) μ) : ‖μ‖ ≠ 1 := by
  refine ha.model_hyperbolic (ψ := h ∘ QuotientAddGroup.mk) ?_ ?_ hm hμ
  · exact (h.continuous.comp QuotientAddGroup.continuous_mk).continuousAt
  · filter_upwards [isolated_in_discrete (S := (Γ : Set V)) Γ.zero_mem] with v hv
    intro he
    exact hv ((QuotientAddGroup.eq_zero_iff v).mp (h.injective he))

end SmoothDynamics.RankOne
