/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Sections
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Deforming an action by translations along the fibers

The construction in the converse of Theorem B works with an arbitrary
group acting on a space with a compatible vertical vector action. We form
the actual conjugated group action. Smoothness of the differences of a
continuous transfer function need only be checked on generators, even if
the generating set is not symmetric. The resulting maps are jointly
smooth in the real parameter and the point on the manifold.

For the obstruction to smoothness of the marking we use two geometric
inputs. The projection is a surjective submersion and the action graph
`(v,x) ↦ (x, v +ᵥ x)` is an immersion. No smoothness of the transfer
function is required for construction of the perturbed action.
-/

@[expose] public section

open Manifold Function
open scoped ContDiff

namespace SmoothDynamics.RankOne

/-- The linear representation describes the effect of each group
element on translations. Stabilizers of the translations are allowed. -/
structure VerticalData (Γ X Y V : Type*) [Group Γ] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [AddAction V X] where
  /-- The original action. -/
  ρ : Γ →* Equiv.Perm X
  /-- The base used to select a translation on each fiber. -/
  q : X → Y
  /-- The representation on the abelian space of translations. -/
  L : Γ →* (V →L[ℝ] V)
  /-- Translations stay in the same fiber. -/
  vertical : ∀ v : V, ∀ x, q (v +ᵥ x) = q x
  /-- The compatibility of the two actions. -/
  covariance : ∀ g (v : V) x, ρ g (v +ᵥ x) = L g v +ᵥ ρ g x

namespace VerticalData

variable {Γ X Y V : Type*} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddAction V X] (D : VerticalData Γ X Y V) (η : Y → V)

/-- A parameter-dependent fiber translation. -/
def shift (t : ℝ) (x : X) : X := (t • η (D.q x)) +ᵥ x

theorem shift_add (s t : ℝ) (x : X) :
    D.shift η s (D.shift η t x) = D.shift η (s + t) x := by
  unfold shift
  rw [D.vertical, vadd_vadd, add_smul]

@[simp] theorem shift_zero (x : X) : D.shift η 0 x = x := by
  simp [shift]

/-- No regularity is needed to invert a fiber translation. -/
def marking (t : ℝ) : Equiv.Perm X where
  toFun := D.shift η t
  invFun := D.shift η (-t)
  left_inv x := by rw [D.shift_add, neg_add_cancel, D.shift_zero]
  right_inv x := by rw [D.shift_add, add_neg_cancel, D.shift_zero]

theorem change_of_marking (s t : ℝ) (x : X) :
    D.marking η t ((D.marking η s).symm x) = D.shift η (t - s) x :=
  D.shift_add η t (-s) x

/-- Conjugation gives all relations of the group at once. -/
def perturbed (t : ℝ) : Γ →* Equiv.Perm X :=
  (MulAut.conj (D.marking η t)).toMonoidHom.comp D.ρ

theorem conjugates (t : ℝ) (g : Γ) :
    Semiconj (D.shift η t) (D.ρ g) (D.perturbed η t g) := by
  intro x
  change _ = D.shift η t (D.ρ g (D.shift η (-t) (D.shift η t x)))
  rw [D.shift_add, neg_add_cancel, D.shift_zero]

theorem perturbed_zero : D.perturbed η 0 = D.ρ := by
  ext g x
  simpa only [D.shift_zero] using (D.conjugates η 0 g x).symm

/-- The defect of the transfer function along one group element. -/
def defect (g : Γ) (x : X) : V := η (D.q (D.ρ g x)) - D.L g (η (D.q x))

/-- The formula for the deformed generator, valid on every group element. -/
theorem perturbed_apply (t : ℝ) (g : Γ) (x : X) :
    D.perturbed η t g x = (t • D.defect η g x) +ᵥ D.ρ g x := by
  change D.shift η t (D.ρ g (D.shift η (-t) x)) = _
  unfold shift defect
  rw [D.covariance, D.vertical, map_smul, neg_smul, vadd_vadd, smul_sub, sub_eq_add_neg]

/-- Every quotient on which the translations act trivially retains its
original dynamics. The target can differ from the base of the transfer. -/
theorem preserves_quotient {Z : Type*} (q' : X → Z)
    (hv : ∀ v : V, ∀ x, q' (v +ᵥ x) = q' x) (t : ℝ) (g : Γ) (x : X) :
    q' (D.perturbed η t g x) = q' (D.ρ g x) := by
  rw [D.perturbed_apply, hv]

theorem unchanged {g : Γ} (hq : ∀ x, D.q (D.ρ g x) = D.q x)
    (hL : ∀ v, D.L g v = v) (t : ℝ) :
    D.perturbed η t g = D.ρ g := by
  ext x
  rw [D.perturbed_apply, defect, hq, hL, sub_self, smul_zero, zero_vadd]

theorem defect_of_equation {g : Γ} {B : Y → Y} {ψ : Y → V}
    (hq : Semiconj D.q (D.ρ g) B) (he : ∀ y, η (B y) - D.L g (η y) = ψ y) :
    D.defect η g = ψ ∘ D.q := by
  funext x
  rw [defect, hq x, he, comp_apply]

theorem defect_mul (g h : Γ) (x : X) :
    D.defect η (g * h) x = D.defect η g (D.ρ h x) + D.L g (D.defect η h x) := by
  unfold defect
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, mul_apply_eq_comp, map_sub,
    sub_add_sub_cancel]

theorem defect_inv (g : Γ) (x : X) :
    D.defect η g⁻¹ x = -(D.L g⁻¹ (D.defect η g (D.ρ g⁻¹ x))) := by
  have h := D.defect_mul η g⁻¹ g (D.ρ g⁻¹ x)
  rw [inv_mul_cancel, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Equiv.Perm.one_apply] at h
  have hz (y : X) : D.defect η 1 y = 0 := by simp [defect]
  rw [hz] at h
  exact eq_neg_of_add_eq_zero_left h.symm

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y] [ContinuousVAdd V X]

/-- A continuous transfer produces a homeomorphism, with explicit inverse. -/
def homeomorph (hq : Continuous D.q) (hη : Continuous η) (t : ℝ) : X ≃ₜ X where
  toEquiv := D.marking η t
  continuous_toFun := (continuous_const.smul (hη.comp hq)).vadd continuous_id
  continuous_invFun := (continuous_const.smul (hη.comp hq)).vadd continuous_id

end Topology

section Smooth

variable {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace X] [ChartedSpace H X]

/-- Smoothness of the defect extends from any generating set. -/
theorem smooth_defect_of_generators {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    (hρ : ∀ g, ContMDiff I I ∞ (D.ρ g))
    (hd : ∀ g ∈ S, ContMDiff I 𝓘(ℝ, V) ∞ (D.defect η g)) (g : Γ) :
    ContMDiff I 𝓘(ℝ, V) ∞ (D.defect η g) := by
  have hg : g ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact hd g hg
  | one =>
    have hz : D.defect η 1 = fun _ => 0 := by ext; simp [defect]
    rw [hz]
    exact contMDiff_const
  | mul g h _ _ hg hh =>
    simp_rw [show D.defect η (g * h) = _ from funext (D.defect_mul η g h)]
    exact (hg.comp (hρ h)).add ((D.L g).contMDiff.comp hh)
  | inv g _ hg =>
    rw [show D.defect η g⁻¹ = _ from funext (D.defect_inv η g)]
    exact ((D.L g⁻¹).contMDiff.comp (hg.comp (hρ g⁻¹))).neg

/-- Smooth dependence on both parameter and point, although the conjugating
homeomorphism need only be continuous in the point. -/
theorem smooth_perturbed [ContMDiffVAdd 𝓘(ℝ, V) I ∞ V X]
    {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    (hρ : ∀ g, ContMDiff I I ∞ (D.ρ g))
    (hd : ∀ g ∈ S, ContMDiff I 𝓘(ℝ, V) ∞ (D.defect η g)) (g : Γ) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × X => D.perturbed η p.1 g p.2) := by
  simp_rw [D.perturbed_apply]
  have hf : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (@Prod.fst ℝ X) := contMDiff_fst
  have hs : ContMDiff (𝓘(ℝ).prod I) I ∞ (@Prod.snd ℝ X) := contMDiff_snd
  exact (hf.smul ((D.smooth_defect_of_generators η hS hρ hd g).comp hs)).vadd
    ((hρ g).comp hs)

/-- Recover a continuous translation parameter from a smooth graph. The
immersion hypothesis permits discrete stabilizers. -/
theorem smooth_displacement {u : X → V}
    (hgraph : IsImmersion (𝓘(ℝ, V).prod I) (I.prod I) ∞
      (fun p : V × X => (p.2, p.1 +ᵥ p.2)))
    (hu : Continuous u) (h : ContMDiff I I ∞ (fun x => u x +ᵥ x)) :
    ContMDiff I 𝓘(ℝ, V) ∞ u := by
  have hp : ContMDiff I (𝓘(ℝ, V).prod I) ∞ (fun x : X => (u x, x)) :=
    (ContMDiff.iff_comp_isImmersion hgraph).mpr
      ⟨hu.prodMk continuous_id, contMDiff_id.prodMk h⟩
  exact contMDiff_fst.comp hp

variable [TopologicalSpace Y] [ChartedSpace G Y]

/-- Smoothness of any nonzero member of the translations forces smoothness
of the original transfer function on the base. -/
theorem smooth_transfer_of_smooth_shift [I.Boundaryless]
    (hq : IsSubmersion I J ∞ D.q) (hs : Surjective D.q)
    (hgraph : IsImmersion (𝓘(ℝ, V).prod I) (I.prod I) ∞
      (fun p : V × X => (p.2, p.1 +ᵥ p.2)))
    (hη : Continuous η) {t : ℝ} (ht : t ≠ 0)
    (h : ContMDiff I I ∞ (D.shift η t)) : ContMDiff J 𝓘(ℝ, V) ∞ η := by
  apply (smooth_iff_precomp hq hs).mpr
  have hu : Continuous (fun x => t • η (D.q x)) :=
    continuous_const.smul (hη.comp hq.contMDiff.continuous)
  have hm := smooth_displacement hgraph hu h
  have hr : ContMDiff I 𝓘(ℝ, V) ∞ (fun x => t⁻¹ • t • η (D.q x)) :=
    (contMDiff_const (I' := 𝓘(ℝ)) (c := t⁻¹)).smul hm
  simpa only [inv_smul_smul₀ ht, comp_def] using hr

end Smooth

end VerticalData

end SmoothDynamics.RankOne
