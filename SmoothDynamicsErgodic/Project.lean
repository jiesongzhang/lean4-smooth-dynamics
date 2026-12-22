/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamicsErgodic.Orbit

/-!
# Derivatives of a smooth factor over an observed orbit

For the invariant graph application, take the observation to be the section.
The base observation is then the identity. Using proj ∘ φ up to this point keeps
all target tangent spaces definitionally equal to the correct fibers.
-/

@[expose] public section

noncomputable section
open MeasureTheory ErgodicTheory Bundle Manifold
open scoped Topology

namespace SmoothDynamics.Frame

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "T(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {X : Type} [MeasurableSpace X] {T : X ≃ᵐ X} {d n : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace E(d) M] [IsManifold I(d) 1 M]
    [RiemannianBundle T(d,M)]
    [TopologicalSpace N] [MeasurableSpace N] [ChartedSpace E(n) N] [IsManifold I(n) 1 N]
    [RiemannianBundle T(n,N)] {φ : X → N} {F : N ≃ N} {f : M ≃ M} {proj : N → M}

theorem mat_apply (u : Choice n N) (l : Choice d M) (proj : N → M) (z : N)
    (v : TangentSpace I(n) z) :
    mat u l proj z (u.e z v) = l.e (proj z) (mfderiv I(n) I(d) proj z v) := by
  simp [mat]

theorem mat_surjective (u : Choice n N) (l : Choice d M) (z : N)
    (hs : Function.Surjective (mfderiv I(n) I(d) proj z)) :
    Function.Surjective (mat u l proj z) := by
  intro y
  obtain ⟨w, hw⟩ := (l.e (proj z)).surjective y
  obtain ⟨v, hv⟩ := hs w
  exact ⟨u.e z v, by rw [mat_apply, hv, hw]⟩

theorem mat_kernel (u : Choice n N) (l : Choice d M) (proj : N → M)
    (z : N) (hd : d < n) :
    LinearMap.ker (mat u l proj z).toLinearMap ≠ ⊥ := by
  intro he
  have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hle
  exact hd.not_ge hle

theorem mat_semiconj (u : Choice n N) (l : Choice d M)
    (hF : ContMDiff I(n) I(n) 1 F) (hf : ContMDiff I(d) I(d) 1 f)
    (hproj : ContMDiff I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F f)
    (hφ : Function.Semiconj φ T F) (x : X) (v : E(n)) :
    (mat u l proj ∘ φ) (T x)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) ((gen u F ∘ φ) x) v) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((gen l f ∘ (proj ∘ φ)) x) ((mat u l proj ∘ φ) x v) := by
  have he := congrArg (fun g => mat u l g (φ x)) hfac.comp_eq
  change mat u l (proj ∘ F) (φ x) = mat u l (f ∘ proj) (φ x) at he
  rw [mat_comp u u l hF hproj, mat_comp u l l hproj hf] at he
  simp only [Function.comp_apply, to_gen, hφ x]
  exact DFunLike.congr_fun he v

end SmoothDynamics.Frame
