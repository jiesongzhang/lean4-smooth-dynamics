import PesinBridge.TubePartner
import PesinBridge.FlatCoordinates
import PesinBridge.ComplementProjection

/-!
# Compact families of fast plaques in one coordinate system

A center need not be uniquely determined by its plaque. Distinct
centers on the same plaque yield the same parametrization throughout
the common window. Lipschitz bounds are imposed on the ambient chart.
No transverse Jacobian or absolute continuity is built into the box.
-/

open Set Filter MeasureTheory Metric
open scoped NNReal MeasureTheory
namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {k du : ℕ}

/-- A positive compact center block with a common plaque window. -/
structure FastBox (μ : Measure X) (f : X ≃ X) (t : ℝ) (k du : ℕ) where
  D : Set X
  A : Set X
  B : Set E(du)
  π : X → E(du)
  ρ : X → E(k-du)
  q : X × E(du) → X
  R : ℝ
  dim : Module.finrank ℝ (E(du) × E(k-du)) = k
  compactD : IsCompact D
  compactA : IsCompact A
  compactB : IsCompact B
  sub : A ⊆ D
  pos : 0 < μ A
  radius : 0 < R
  lip : ∃ L : ℝ≥0, LipschitzOnWith L (fun x => (π x, ρ x)) D
  lower : ∃ J : ℝ≥0, ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ J * dist (π x, ρ x) (π y, ρ y)
  window : ∀ x ∈ A, π x ∈ interior B
  cont : ContinuousOn q (A ×ˢ B)
  maps : ∀ x ∈ A, ∀ u ∈ B, q (x,u) ∈ D ∩ Tube f t R x ∧ π (q (x,u)) = u
  center : ∀ x ∈ A, q (x,π x) = x
  coherent : ∀ x ∈ A, ∀ y ∈ A, ∀ s ∈ B, q (x,s) = q (y,s) → ∀ u ∈ B, q (x,u) = q (y,u)
  leaf : ∀ x ∈ A, ∀ u ∈ B, q (x,u) ∈ FastLeaf f t x

end InvariantGraphs
