import TheoremBBridge.CUTorusModel
import TheoremBBridge.CUTorusDescent
import RenormalisationCLT.Pesin.RegularityReduction

/-!
# The uniform C¹ neighborhood on the flat three-torus

Both conditions compare actual maps on the compact quotient. The second
uses the differential in the global orthonormal frame. We identify the
matrix of the unperturbed map with the linear map on the cover.
-/

open Manifold Set Filter Bundle
open scoped Topology Manifold ContDiff
open RenormalisationCLT.Pesin InvariantGraphs

namespace LedrappierYoung.StrongArc.Cone.FlatTorus
noncomputable section
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "TorusI" => 𝓘(ℝ,E)

def matrix (f : Space ≃ₘ^2⟮TorusI, TorusI⟯ Space) (x : Space) : E →L[ℝ] E :=
  (frame.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap

set_option maxHeartbeats 1500000 in
theorem matrix_product (A : HyperbolicBlock) (x : Space) :
    matrix (product A) x = (A.model periods).toContinuousLinearMap := by
  ext1 v
  apply (frame.q (product A x)).injective
  have h : frame.q (product A x) (matrix (product A) x v) =
      mfderiv TorusI TorusI (product A) x (frame.q x v) :=
    frame.action_apply (C1PlusHolderDiffeo.ofContMDiffTwo (product A)) x v
  rw [h, mfderiv, ite_eq_left ((product_smooth A).mdifferentiable (by decide) x)]
  change fderivWithin ℝ (chartAt E (product A x) ∘ product A ∘ proj)
    (range id) (chartAt E x x) v = _
  rw [range_id, fderivWithin_univ, product_deriv]
  rfl

/-- The two uniform inequalities defining the perturbation window. -/
def Near (A : HyperbolicBlock) (f : Space ≃ₘ^2⟮TorusI, TorusI⟯ Space) (δ : ℝ) : Prop :=
  (∀ x, dist (f x) (product A x) < δ) ∧
  (∀ x, ‖matrix f x - matrix (product A) x‖ < δ)

theorem near_product (A : HyperbolicBlock) {δ : ℝ} (hδ : 0 < δ) :
    Near A (product A) δ := by
  simp [Near, hδ]

theorem near_iff (A : HyperbolicBlock) (f : Space ≃ₘ^2⟮TorusI, TorusI⟯ Space) (δ : ℝ) :
    Near A f δ ↔
      (∀ p, dist (f (cover.proj p)) (cover.proj (A.model periods p)) < δ) ∧
      (∀ x, ‖matrix f x - (A.model periods).toContinuousLinearMap‖ < δ) := by
  simp only [Near, matrix_product]
  refine and_congr_left fun _ => ⟨fun h p => ?_, fun h x => ?_⟩
  · change dist (f (proj p)) (proj (A.model periods p)) < δ
    rw [← product_proj]
    exact h _
  obtain ⟨v,rfl⟩ := surjective_proj x
  rw [product_proj]
  exact h v

/-- The map and its first derivative written in the global frame. -/
def firstJet (f : Space ≃ₘ^2⟮TorusI, TorusI⟯ Space) :
    C(Space, Space) × C(Space, E →L[ℝ] E) :=
  (⟨f,f.contMDiff.continuous⟩,
   ⟨matrix f, continuous_clm_apply.mpr fun v =>
      (frame.smooth_columns (C1PlusHolderDiffeo.ofContMDiffTwo f) f.contMDiff v).continuous⟩)

/-- In the uniform topology of first jets this is exactly an open ball. -/
theorem near_iff_firstJet (A : HyperbolicBlock) (f : Space ≃ₘ^2⟮TorusI, TorusI⟯ Space)
    (δ : ℝ) :
    Near A f δ ↔ firstJet f ∈ Metric.ball (firstJet (product A)) δ := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, ContinuousMap.dist_lt_iff_of_nonempty,
    ContinuousMap.dist_lt_iff_of_nonempty]
  change Near A f δ ↔ (∀ x, dist (f x) (product A x) < δ) ∧
    (∀ x, dist (matrix f x) (matrix (product A) x) < δ)
  simp only [Near, dist_eq_norm]

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
