import TheoremBBridge.GraphBoundLocal

/-!
# The ambient distance is controlled by base displacement and chord

Select the smaller of the two signed distances for the unit vectors.
Changing the sign leaves the projective point unchanged. No global
orientation of the invariant bundle is used.
-/

open Manifold Bundle Set Metric
open scoped Topology Manifold ContDiff NNReal
open RenormalisationCLT.Pesin InvariantGraphs
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.RealPlane

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

open FlatTorus ProjectiveModel ProjectiveBundle

set_option maxHeartbeats 1400000

theorem framedPoint_chord :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : Space, ∀ v w : E(3), ‖v‖ = 1 → ‖w‖ = 1 →
      dist (framedPoint (x,v)) (framedPoint (y,w)) ≤ B * max (dist x y) (chord v w) := by
  obtain ⟨K,hK⟩ := framedPoint_lipschitz
  refine ⟨max 1 K,lt_max_of_lt_left zero_lt_one,fun x y v w hv hw => ?_⟩
  have hy : (y,w) ∈ ((univ : Set Space) ×ˢ sphere (0 : E(3)) 1) :=
    ⟨mem_univ _,by simpa only [mem_sphere,dist_zero_right] using hw⟩
  have h (u : E(3)) (hu : ‖u‖ = 1) :
      dist (framedPoint (x,u)) (framedPoint (y,w)) ≤
        max 1 (K : ℝ) * max (dist x y) ‖w - u‖ := by
    have hx : (x,u) ∈ ((univ : Set Space) ×ˢ sphere (0 : E(3)) 1) :=
      ⟨mem_univ _,by simpa only [mem_sphere,dist_zero_right] using hu⟩
    have hd := hK.dist_le_mul (y,w) hy (x,u) hx
    rw [dist_comm (framedPoint _),Prod.dist_eq,dist_comm y x,dist_eq_norm w u] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (le_max_of_le_left dist_nonneg))
  rcases le_total ‖w - v‖ ‖w + v‖ with hs | hs
  · rw [chord,min_eq_left hs]
    exact h v hv
  have hn : FlatTorus.frame.q x v ≠ 0 :=
    (FlatTorus.frame.q x).map_ne_zero_iff.mpr (norm_pos_iff.mp (hv.symm ▸ zero_lt_one))
  have he : framedPoint (x,-v) = framedPoint (x,v) := by
    change RealPlane.direction x (FlatTorus.frame.q x (-v)) =
      RealPlane.direction x (FlatTorus.frame.q x v)
    rw [map_neg]
    exact (RealPlane.direction_eq x (neg_ne_zero.mpr hn) hn).mpr ⟨-1,neg_one_smul ℝ _⟩
  rw [chord,min_eq_right hs,← he,← sub_neg_eq_add]
  exact h (-v) (by rwa [norm_neg])

/-- The flat-frame distance of unoriented lines and the base distance
together control the Riemannian distance on the center graph. -/
theorem graph_bound (f : Space ≃ₘ^2⟮I(3), I(3)⟯ Space)
    {L : Fin 3 → ∀ x : Space, Submodule ℝ (TangentSpace I(3) x)}
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hE : ∃ E, Nonempty (LineFrame FlatTorus.frame (C1PlusHolderDiffeo.ofContMDiffTwo f) E L)) :
    let φ := graph (f := f.toEquiv) RealPlane.direction (hL 1)
    let u := FlatTorus.frame.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)
    ∃ B : ℝ, 0 < B ∧ ∀ x y, dist (φ x) (φ y) ≤ B * max (dist x y) (dist (u x) (u y)) := by
  intro φ u
  obtain ⟨A,⟨R⟩⟩ := hE
  have hu : StrongArc.direction A = u := R.direction_eq
  have hg (x : Space) : φ x = framedPoint (x,A x (axis 1)) :=
    torus_projective.bundle.graph_eq (f := f.toEquiv) (hL 1) (R.aligned x 1)
      (norm_pos_iff.mp ((R.unit_column x 1).symm ▸ zero_lt_one))
  obtain ⟨B,hB,h⟩ := framedPoint_chord
  refine ⟨B,hB,fun x y => ?_⟩
  rw [hg,hg,← hu,dist_direction]
  exact h x y _ _ (R.unit x 1) (R.unit y 1)

end
end LedrappierYoung.Vertical
