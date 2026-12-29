import TheoremBBridge.SlopeLines
import Mathlib.Topology.MetricSpace.Closeds

/-!
# The canonical unoriented direction of the center

Represent a line by its two antipodal unit generators in the fixed
frame. The Hausdorff distance on this pair is exactly the projective
chord. This construction is continuous even if the chosen columns
change sign arbitrarily.
-/

open Set Filter Metric TopologicalSpace Manifold Bundle
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

noncomputable section

variable {W : Type} [NormedAddCommGroup W]

def antipodes (v : W) : NonemptyCompacts W :=
  ⟨⟨{v, -v}, (Set.finite_singleton (-v)).insert v |>.isCompact⟩, v, by simp⟩

@[simp] theorem mem_antipodes {u v : W} :
    u ∈ antipodes v ↔ u = v ∨ u = -v := Iff.rfl

theorem antipodes_neg (v : W) : antipodes (-v) = antipodes v := by
  apply SetLike.ext
  intro u
  rw [mem_antipodes, mem_antipodes, neg_neg, or_comm]

theorem dist_antipodes_le (v w : W) : dist (antipodes v) (antipodes w) ≤ dist v w := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  apply hausdorffDist_le_of_mem_dist dist_nonneg
  · intro x hx
    rcases mem_antipodes.mp hx with rfl | rfl
    · exact ⟨w, mem_antipodes.mpr (.inl rfl), le_rfl⟩
    · exact ⟨-w, mem_antipodes.mpr (.inr rfl), by rw [dist_eq_norm, neg_sub_neg, ← dist_eq_norm, dist_comm]⟩
  · intro x hx
    rcases mem_antipodes.mp hx with rfl | rfl
    · exact ⟨v, mem_antipodes.mpr (.inl rfl), dist_comm _ _ |>.le⟩
    · exact ⟨-v, mem_antipodes.mpr (.inr rfl), by rw [dist_eq_norm, neg_sub_neg, ← dist_eq_norm]⟩

theorem dist_antipodes (v w : W) : dist (antipodes v) (antipodes w) = chord v w := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · rw [← dist_eq_norm, dist_comm]
    exact dist_antipodes_le _ _
  · have h := dist_antipodes_le (-v) w
    rw [antipodes_neg, dist_comm (-v), dist_eq_norm, sub_neg_eq_add] at h
    exact h
  · rw [dist_comm, TopologicalSpace.NonemptyCompacts.dist_eq]
    refine le_trans ?_ (infDist_le_hausdorffDist_of_mem
      (show w ∈ (antipodes w : Set W) from mem_antipodes.mpr (.inl rfl))
      (edist_ne_top (antipodes w) (antipodes v)))
    apply (le_infDist (antipodes v).nonempty).mpr
    intro y hy
    rcases mem_antipodes.mp hy with rfl | rfl
    · rw [dist_eq_norm]
      exact min_le_left _ _
    · rw [dist_eq_norm, sub_neg_eq_add]
      exact min_le_right _ _

theorem continuous_antipodes : Continuous (antipodes : W → NonemptyCompacts W) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using dist_antipodes_le x y)).continuous

variable [NormedSpace ℝ W] {X : Type}

/-- The canonical observed direction, insensitive to orientation. -/
def direction (E : X → H ≃L[ℝ] W) (x : X) : NonemptyCompacts W := antipodes (E x (axis 1))

theorem dist_direction (E : X → H ≃L[ℝ] W) (x y : X) :
    dist (direction E x) (direction E y) = centerChord E x y := dist_antipodes _ _

def AngleComparison.canonical [MetricSpace X] (E : X → H ≃L[ℝ] W) :
    AngleComparison E (direction E) where
  B := 1
  hB := le_rfl
  r := 1
  hr := one_pos
  lower x y _ := by rw [dist_direction, one_mul]
  upper x y _ := by rw [dist_direction, one_mul]

end

end LedrappierYoung.StrongArc
