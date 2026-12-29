import RenormalisationCLT.Pesin.Defs.SRB
import PesinBridge.PartialEntropy

/-!
# Increasing subordinate generators from inner and outer tube bounds
-/

open Filter MeasureTheory Set RenormalisationCLT.Pesin

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {f : X ≃ X} {t : ℝ} {P : MeasurablePartition X}

/-- Geometric properties of the partition, independent of conditional laws. -/
structure FastAtoms (μ : Measure X) (f : X ≃ X) (t : ℝ)
    (P : MeasurablePartition X) : Prop where
  increasing : MeasurableSpace.pi.comap P.index ≤ (MeasurableSpace.pi.comap P.index).comap f
  inner : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ P.atom x
  outer : ∀ᵐ x ∂μ, ∃ R : ℝ, P.atom x ⊆ Tube f t R x
  block : ∃ (R : ℝ) (D : Set X), MeasurableSet D ∧ 0 < μ D ∧ ∀ x ∈ D, P.atom x ⊆ Tube f t R x

theorem FastAtoms.leaf (p : FastAtoms μ f t P)
    (hleaf : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f t R x ⊆ FastLeaf f t x) :
    ∀ᵐ x ∂μ, ∀ y, P.index y = P.index x → y ∈ FastLeaf f t x := by
  filter_upwards [p.outer, hleaf] with x hx hl
  obtain ⟨R, hR⟩ := hx
  exact fun _ hy => hl R (hR hy)

theorem FastAtoms.subordinate [BorelSpace X] [CompactSpace X]
    (p : FastAtoms μ f t P)
    (hleaf : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f t R x ⊆ FastLeaf f t x) :
    IncreasingSubordinate μ f t P.index := by
  refine ⟨P.measurable_index, p.increasing, univ, MeasurableSet.univ, ae_of_all _ mem_univ, ?_⟩
  filter_upwards [p.leaf hleaf, p.inner] with x hx hy
  exact ⟨fun y _ => hx y, by simpa [MeasurablePartition.atom] using hy⟩

end InvariantGraphs
