import PesinBridge.TubeLocal

/-!
# Intrinsic topology on every branch of a fast leaf

At every parameter, small closed backward tubes form a neighborhood
basis for the immersed leaf. The topology is relative to the leaf.
-/

open Set Filter Topology

namespace InvariantGraphs

variable {X U : Type*} [MetricSpace X] [TopologicalSpace U]

def TubeTopology (T : X ≃ X) (t : ℝ) (P : U → X) : Prop :=
  ∀ u, (∀ W ∈ 𝓝 u, ∃ R > (0 : ℝ), Tube T t R (P u) ⊆ P '' W) ∧
    ∀ R > (0 : ℝ), P ⁻¹' Tube T t R (P u) ∈ 𝓝 u

end InvariantGraphs
