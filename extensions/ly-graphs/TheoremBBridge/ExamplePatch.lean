import TheoremBBridge.ExampleMetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# The affine patch is bi-Lipschitz on compact subsets

The inverse uses the ratio of the entries of the first stored column.
It is only needed near the compact set of matrices in this patch.
-/

open Manifold Set Filter Topology
open scoped Topology ContDiff NNReal
open InvariantGraphs.ExampleProjective InvariantGraphs.ExampleVertical

namespace LedrappierYoung.CatModel
noncomputable section

def embedMatrix (v : V) := columns (v,1)
def recover (p : Columns) := p.1.2⁻¹ • p.1.1

theorem coeff_ne (v : V) : (embedMatrix v).1.2 ≠ 0 := by
  change (1 / sqLength (v,1)) * 1 ≠ 0
  exact mul_ne_zero (div_ne_zero one_ne_zero (sq_pos (affine_ne_zero v)).ne') one_ne_zero

theorem recover_matrix (v : V) : recover (embedMatrix v) = v := by
  change ((1 / sqLength (v,1)) * 1)⁻¹ • ((1 / sqLength (v,1)) • v) = v
  rw [mul_one, inv_smul_smul₀ (div_ne_zero one_ne_zero (sq_pos (affine_ne_zero v)).ne')]

theorem smooth_matrix : ContDiff ℝ 1 embedMatrix := by
  have h (v : V) : sqLength (v,1) ≠ 0 := (sq_pos (affine_ne_zero v)).ne'
  have hs : ContDiff ℝ 1 sqLength := by unfold sqLength; fun_prop
  unfold embedMatrix columns col
  fun_prop (disch := exact h _)

theorem smooth_recover (v : V) : ContDiffAt ℝ 1 recover (embedMatrix v) := by
  have h : ContDiffAt ℝ 1 (fun p : Columns => p.1.2) (embedMatrix v) := by fun_prop
  exact (h.inv (coeff_ne v)).smul (by fun_prop)

private theorem compact_lip {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (hs : IsCompact s) (h : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    ∃ K, LipschitzOnWith K f s := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro x hx
  obtain ⟨K,t,ht,hf⟩ := (h x hx).exists_lipschitzOnWith
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hf⟩

theorem compact_patch {K : Set V} (hK : IsCompact K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ embed '' K, ∀ y ∈ embed '' K,
      dist (coords x) (coords y) ≤ B * dist x y ∧
      dist x y ≤ B * dist (coords x) (coords y) := by
  obtain ⟨A,hA⟩ := compact_lip hK (fun v _ => smooth_matrix.contDiffAt (x := v))
  obtain ⟨C,hC⟩ := compact_lip (hK.image smooth_matrix.continuous)
    (f := recover) (by rintro _ ⟨v,_,rfl⟩; exact smooth_recover v)
  let B : ℝ := max 1 (max (A : ℝ) C)
  refine ⟨B,le_max_left _ _,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [coords_embed, coords_embed, dist_projector, projector_embed, projector_embed]
  have h₁ := hC.dist_le_mul _ (mem_image_of_mem embedMatrix hx) _ (mem_image_of_mem embedMatrix hy)
  rw [recover_matrix, recover_matrix] at h₁
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _))
    dist_nonneg), (hA.dist_le_mul _ hx _ hy).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) dist_nonneg)⟩

end
end LedrappierYoung.CatModel
