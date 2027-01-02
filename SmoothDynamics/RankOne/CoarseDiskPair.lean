/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseOpposite
public import SmoothDynamics.RankOne.CoarseDiskDerivative
public import SmoothDynamics.RankOne.CoarseDiskDimension

/-!
# Dimension of a pair of opposite stable atlases

Local coverage at a single base point suffices to recover the total
dimension. The derivative of the observed product is tested at the center.
-/

@[expose] public section

open Bundle Function Manifold Topology
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

universe u

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {g : M ≃ₘ⟮I, I⟯ M}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {e : M → W}
    {J : Bool → Type u} [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, FiniteDimensional ℝ (J i)] {p : ∀ i, M → J i → M}

/-- If the two successive plaques cover a neighborhood of one point
at every scale, their parameter dimensions add up to the dimension
of the manifold. -/
theorem opposite_dimension (ha : IsAnosov I g)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (P : StableAtlas g.toEquiv (p true)) (Q : StableAtlas g.toEquiv.symm (p false))
    (hp : ∀ i x, ContMDiff 𝓘(ℝ, J i) I ∞ (p i x))
    (hj : ∀ i x, Injective (fderiv ℝ (e ∘ p i x) 0))
    (hz : ∀ i x, p i x 0 = x)
    (hd : Continuous (fun a : M × J false ↦ fderiv ℝ (e ∘ p false a.1) a.2))
    (x : M) (ho : ∀ s ∈ 𝓝 (0 : J true × J false),
      (fun z : J true × J false ↦ p false (p true x z.1) z.2) '' s ∈ 𝓝 x) :
    Module.finrank ℝ (∀ i, J i) = Module.finrank ℝ E := by
  let B : (∀ i, J i) ≃ₗ[ℝ] (J true × J false) :=
    { toFun := fun v ↦ (v true, v false)
      invFun := fun z ↦ Bool.rec (motive := J) z.2 z.1
      left_inv := by intro v; funext i; cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f := fun z : J true × J false ↦ p false (p true x z.1) z.2
  have h₁ : Continuous (fun z : J true × J false ↦ (x, z.1)) :=
    continuous_const.prodMk continuous_fst
  have hc : Continuous f :=
    Q.joint.comp ((P.joint.comp h₁).prodMk continuous_snd)
  have h₀ : f 0 = x := (hz false (p true x 0)).trans (hz true x)
  have hφ (i) (y) : Differentiable ℝ (e ∘ p i y) :=
    (contMDiff_iff_contDiff.mp (he.comp (hp i y))).differentiable (by simp)
  let D := (fderiv ℝ (e ∘ p true x) 0).coprod (fderiv ℝ (e ∘ p false x) 0)
  have hf : HasFDerivAt (e ∘ f) D 0 :=
    disk_product_derivative (e := e) (p := p true) (q := p false)
      (hz true) (hz false) P.joint (hφ true) (hφ false) hd x
  let A := assembleFrame J (fun i ↦ centerTangent I (p i x) (hz i x))
  have hA : Injective A := opposite_injective (J := J) (p := p) ha he hi P Q hp hj hz x
  have h (v : ∀ i, J i) : mfderiv I 𝓘(ℝ, W) e x (A v) = D (B v) := by
    unfold A
    rw [assembleFrame_apply, show (Finset.univ : Finset Bool) = {true, false} by decide,
      Finset.sum_pair (by decide : true ≠ false), map_add]
    exact congrArg₂ (· + ·) (centerTangent_test (hz true x) (hp true x 0) he (v true))
      (centerTangent_test (hz false x) (hp false x 0) he (v false))
  have hl : Injective D := by
    intro z w hzw
    obtain ⟨v, rfl⟩ := B.surjective z
    obtain ⟨u, rfl⟩ := B.surjective w
    exact congrArg B (hA (hi x ((h v).trans (hzw.trans (h u).symm))))
  refine B.finrank_eq.trans (dimension_of_observed_product he hi hc.continuousAt hf hl ?_)
  rw [h₀]
  exact ho

end SmoothDynamics.RankOne.Coarse
