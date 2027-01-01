/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.BoundedOrbit
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Finite image on the quotient of a translation stabilizer

All linear maps preserving a displacement function and a spanning discrete
set form a finite family once the displacement has no null line. For each
generator the bound is uniform over the whole family. Evaluation on finitely
many generators then embeds the family into a finite product. No spectral
restriction or group structure on the family is needed.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

/-- Finite pointwise images on a spanning set determine only finitely many
linear maps. The spanning set itself may be infinite. -/
theorem finite_of_finite_images_on_spanning
    {k V W : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W]
    (S : Set V) (hs : Submodule.span k S = ⊤) (F : Set (V →ₗ[k] W))
    (hF : ∀ x ∈ S, ((fun T : V →ₗ[k] W ↦ T x) '' F).Finite) : F.Finite := by
  obtain ⟨v, hv, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq k S
  let ev := fun T : V →ₗ[k] W ↦ fun i ↦ T (v i)
  have hi : Function.Injective ev := by
    intro T U h
    apply LinearMap.ext_on_range (hspan.trans hs)
    intro i
    exact congrFun h i
  refine Set.Finite.of_finite_image ?_ hi.injOn
  apply Set.forall_finite_image_eval_iff.mp
  intro i
  rw [Set.image_image]
  exact hF (v i) (hv i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The full collection of linear maps preserving both the observable's
displacement and the lattice is finite. In linear coordinates the only
lattice conditions needed are spanning and finiteness in bounded balls. -/
theorem finite_lattice_symmetries
    {L : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L] [TopologicalSpace L]
    {p : L → ℝ} (hc : Continuous p) (hn : ∀ z, NullLine p z → z = 0)
    (e : L ≃ₗ[ℝ] E) (he : Continuous e.symm)
    (S : Set L) (hs : Submodule.span ℝ S = ⊤)
    (hf : ∀ B : ℝ, {y ∈ S | ‖e y‖ ≤ B}.Finite) :
    {T : Module.End ℝ L | Set.MapsTo T S S ∧ ∀ x, p (T x) = p x}.Finite := by
  have hzero (z : E) (hz : NullLine (p ∘ e.symm) z) : z = 0 := by
    apply e.symm.injective
    rw [map_zero]
    apply hn
    intro t
    simpa only [Function.comp_apply, map_zero, map_smul] using hz t
  apply finite_of_finite_images_on_spanning S hs
  intro x hx
  obtain ⟨B, hb⟩ := bounded_equal_observations (hc.comp he) hzero (e x)
  refine (hf B).subset ?_
  rintro _ ⟨T, ⟨hm, ht⟩, rfl⟩
  refine ⟨hm hx, hb _ ?_⟩
  intro t
  simp only [Function.comp_apply, map_smul, LinearEquiv.symm_apply_apply]
  rw [← map_smul, ht]

/-- An arbitrary family of symmetries of a compact observable has finite
linear image on the quotient once the central kernel has been removed and
the projected lattice is known to be discrete and spanning. -/
theorem TranslationData.finite_linear_image
    {X G ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [LieRing G] [LieAlgebra ℝ G] [LieModule.IsNilpotent G G] [FiniteDimensional ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    {A : G → Equiv.Perm X} {φ : X → ℝ} (d : TranslationData A φ)
    (hcenter : ∀ z, (∀ t : ℝ, ∀ x, φ (A (t • z) x) = φ x) → (∀ y : G, ⁅z, y⁆ = 0) → z = 0)
    (e : G ≃ₗ[ℝ] E) (he : Continuous e.symm)
    (S : Set G) (hs : Submodule.span ℝ S = ⊤)
    (hf : ∀ B : ℝ, {y ∈ S | ‖e y‖ ≤ B}.Finite)
    (ρ : ι → Module.End ℝ G) (hm : ∀ i, Set.MapsTo (ρ i) S S)
    (g : ι → Equiv.Perm X) (hg : ∀ i x, φ (g i x) = φ x)
    (ht : ∀ i y x, φ (A (ρ i y) (g i x)) = φ (g i (A y x))) :
    (Set.range ρ).Finite := by
  have hn := no_nullLine_of_no_central d.displacement_continuous
    (fun z hz ↦ hcenter z ((d.null_iff z).mp hz)) d.conjugation_invariance
  refine (finite_lattice_symmetries d.displacement_continuous hn e he S hs hf).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨hm i, d.displacement_invariant (ρ i) (g i) (hg i) (ht i)⟩

end SmoothDynamics.RankOne
