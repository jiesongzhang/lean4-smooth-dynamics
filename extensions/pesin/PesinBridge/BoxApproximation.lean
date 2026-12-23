import PesinBridge.BoxComparison
import PesinBridge.BoxHolonomy
import PesinBridge.HolonomyApproximation

/-!
# Verifying the local comparison for the canonical holonomy

Neither criterion asks for an independently constructed limiting map.
At a given level only the plaques that meet the center set there matter.
-/

open Set Filter MeasureTheory Metric
open scoped NNReal MeasureTheory
namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {k du : ℕ}

namespace FastBox

variable (b : FastBox μ f t k du) {x y : X} {s u : E(du)}

/-- It suffices to approximate holonomy on almost every slice by
injective maps with bounded Jacobian and vanishing missed target volume. -/
theorem comparison_of_approximation (hs : s ∈ b.B)
    (happ : ∀ᵐ u ∂modelVol du, TransverseApproximation (modelVol (k-du))
      (b.label s '' (b.A ∩ b.π ⁻¹' {u})) (b.ρ '' (b.A ∩ b.π ⁻¹' {u})) (b.holonomy s u)) :
    b.Comparison := by
  obtain ⟨hm, _, hh⟩ := b.holonomy_spec hs
  exact Or.inl ⟨s, hs, SliceTransfer.of_approximation b.compactA b.cont_π b.cont_ρ
    (b.cont_label hs) (b.holonomy s) hm hh b.inj_ρ happ⟩

/-- Alternatively use finite covers of bounded overlap and bounded
volume ratio. Constants can depend on the target level. -/
theorem comparison_of_covers (hs : s ∈ b.B)
    (hcov : ∀ᵐ u ∂modelVol du, TransverseCovers (modelVol (k-du))
      (b.label s '' (b.A ∩ b.π ⁻¹' {u})) (b.ρ '' (b.A ∩ b.π ⁻¹' {u})) (b.holonomy s u)) :
    b.Comparison := by
  obtain ⟨hm, hc, hh⟩ := b.holonomy_spec hs
  exact Or.inl ⟨s, hs, SliceTransfer.of_covers b.compactA b.cont_π b.cont_ρ
    (b.cont_label hs) (b.holonomy s) hm hc hh b.inj_ρ hcov⟩

end FastBox

end InvariantGraphs
