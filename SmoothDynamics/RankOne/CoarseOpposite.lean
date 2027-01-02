/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module


public import SmoothDynamics.RankOne.CoarseTransversality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Complementary tangents for opposite stable atlases

The two coordinate spaces need only have the right total dimension.
The derivative of each plaque is tested in a single smooth embedding.
-/

@[expose] public section

open Bundle Function Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

universe u

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {g : M ≃ₘ⟮I, I⟯ M}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W}
    {J : Bool → Type u} [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, FiniteDimensional ℝ (J i)] {p : ∀ i, M → J i → M}

/-- Opposite stable plaques give independent tangent columns. -/
theorem opposite_injective (ha : IsAnosov I g)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (P : StableAtlas g.toEquiv (p true)) (Q : StableAtlas g.toEquiv.symm (p false))
    (hp : ∀ i x, ContMDiff 𝓘(ℝ, J i) I ∞ (p i x))
    (hj : ∀ i x, Injective (fderiv ℝ (e ∘ p i x) 0))
    (hz : ∀ i x, p i x 0 = x)
    (x : M) :
    Injective (assembleFrame J (fun i ↦ centerTangent I (p i x) (hz i x))) := by
  obtain ⟨S, U, hs⟩ := ha.2
  let B := fun i ↦ centerTangent I (p i x) (hz i x)
  let A := assembleFrame J B
  have hinj (i) : Injective (B i) := by
    intro z w h
    apply hj i x
    rw [← centerTangent_test (hz i x) (hp i x 0) he,
      ← centerTangent_test (hz i x) (hp i x 0) he]
    exact congrArg (mfderiv I 𝓘(ℝ, W) e x) h
  have hu (z) : U x (B true z) = 0 :=
    P.zero_projection ha he hi (hp true) hs.unstable_backward hs.unstable_contraction x z
  have ht (z) : S x (B false z) = 0 :=
    Q.zero_projection (g := g.symm) ha.inverse he hi (hp false) hs.stable_forward
      hs.stable_contraction x z
  have h (v : ∀ i, J i) : A v = B true (v true) + B false (v false) := by
    unfold A
    rw [assembleFrame_apply, show (Finset.univ : Finset Bool) = {true, false} by decide,
      Finset.sum_pair (by decide : true ≠ false)]
  have hS (v : ∀ i, J i) : S x (A v) = B true (v true) := by
    rw [h, map_add, ht, add_zero]
    simpa only [hu, add_zero] using hs.complementary x (B true (v true))
  have hU (v : ∀ i, J i) : U x (A v) = B false (v false) := by
    rw [h, map_add, hu, zero_add]
    simpa only [ht, zero_add] using hs.complementary x (B false (v false))
  have hin : Injective A := by
    intro v w hv
    funext i
    apply hinj i
    cases i with
    | false => rw [← hU, hv, hU]
    | true => rw [← hS, hv, hS]
  exact hin

/-- No transversality hypothesis is needed for stable and unstable
disks of the correct total dimension. -/
theorem opposite_frame (ha : IsAnosov I g)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (P : StableAtlas g.toEquiv (p true)) (Q : StableAtlas g.toEquiv.symm (p false))
    (hp : ∀ i x, ContMDiff 𝓘(ℝ, J i) I ∞ (p i x))
    (hj : ∀ i x, Injective (fderiv ℝ (e ∘ p i x) 0))
    (hz : ∀ i x, p i x 0 = x)
    (hd : Module.finrank ℝ (∀ i, J i) = Module.finrank ℝ E) (x : M) :
    Bijective (assembleFrame J (fun i ↦ centerTangent I (p i x) (hz i x))) := by
  let A := assembleFrame J (fun i ↦ centerTangent I (p i x) (hz i x))
  have hin := opposite_injective (J := J) (p := p) ha he hi P Q hp hj hz x
  have hdim : Module.finrank ℝ (∀ i, J i) = Module.finrank ℝ (TangentSpace I x) := hd
  exact ⟨hin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) hdim).mp hin⟩

end SmoothDynamics.RankOne.Coarse
