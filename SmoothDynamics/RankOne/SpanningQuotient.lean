/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SpanningTest
public import SmoothDynamics.RankOne.TransverseChart

/-!
# The spanning criterion for a smooth quotient

Apply the spanning lemma on the whole preimage of each transverse chart.
Comparisons of neutral plaques lift the slice through every point, giving
full rank. The local product coordinates constructed from full rank then
give smooth transitions, a submersion, and a smooth quotient action.
-/

@[expose] public section

open Filter Function Manifold Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E B H M P Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace Y]
    {I : ModelWithCorners ℝ E H} {q : M → Y} {x : M}
    [I.Boundaryless] [FiniteDimensional ℝ E]

/-- Smoothness of a transverse coordinate pulled back by a continuous
projection, tested on short curves in a chart around a lift. -/
theorem smooth_pullback_of_spanning [FiniteDimensional ℝ B]
    {c : OpenPartialHomeomorph Y B} (hq : Continuous q) (hx : q x ∈ c.source)
    (h : SpanningTest I (c ∘ q) x) : ContMDiffAt I 𝓘(ℝ, B) ∞ (c ∘ q) x := by
  apply h.contMDiffAt
  filter_upwards [hq.continuousAt.eventually (c.open_source.mem_nhds hx)] with y hy
  exact (c.continuousAt hy).comp hq.continuousAt

variable {n : ℕ} [FiniteDimensional ℝ P]

/-- The spanning condition is imposed locally above the chart. No smooth
structure on the quotient appears in this hypothesis. -/
def TransverseChart.Spanning (a : TransverseChart P Y n)
    (I : ModelWithCorners ℝ E H) (q : M → Y) : Prop :=
  ∀ x, q x ∈ a.chart.source → SpanningTest I (a.chart ∘ q) x

theorem TransverseChart.Spanning.smooth {a : TransverseChart P Y n}
    (h : a.Spanning I q) (hq : Continuous q) : a.SmoothPullback I q :=
  fun x hx ↦ smooth_pullback_of_spanning hq hx (h x hx)

variable [IsManifold I ∞ M] {Γ : Type*} [CommGroup Γ] {α : Γ →* Equiv.Perm M}
    {K : Subgroup Γ}

/-- The smooth quotient conclusion from local spanning estimates and
quotient-preserving comparisons on the neutral plaques. -/
theorem IsMaximalFactor.smooth_base_of_spanning (Hq : IsMaximalFactor α K q)
    (ha : ∀ t, ContMDiff I I ∞ (α t)) (a : Y → TransverseChart P Y n)
    (hc : ∀ y, y ∈ (a y).chart.source) (hl : ∀ y, (a y).Lifts I q)
    (hf : ∀ y, (a y).Spanning I q) :
    ∃ _ : ChartedSpace (Fin n → ℝ) Y, IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ Y ∧
      IsSubmersion I 𝓘(ℝ, Fin n → ℝ) ∞ q ∧
      ∃! b : (Γ ⧸ K) →* (Y ≃ₜ Y), (∀ t : Γ, ∀ x, b t (q x) = q (α t x)) ∧
        ∀ t : Γ ⧸ K, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (b t) :=
  Hq.smooth_base_of_slices ha a hc hl fun y ↦ (hf y).smooth Hq.quotient.continuous

end SmoothDynamics.RankOne
