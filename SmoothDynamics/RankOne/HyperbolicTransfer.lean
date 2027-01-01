/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.TorusTransfer
public import SmoothDynamics.RankOne.TorusSpectrum
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# From hyperbolicity to the twisted equation

This is the analytic input to the deformation theorem. We assume
hyperbolicity on the nonzero vertical space and on a positive-dimensional
toral quotient, using the complexified linear maps. We derive both the
summable coefficient orbit and the contracting vector needed on the
torus. If the vertical contraction is in backward time, the transfer
equation is first solved for the inverse generator, then rewritten for
the original one.
-/

@[expose] public section

open Function Manifold
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem summable_vector {L : V →L[ℝ] V} (h : HasContractingVector L) :
    ∃ v : V, v ≠ 0 ∧ Summable fun n : ℕ => ‖(L ^ n) v‖ := by
  obtain ⟨v, hv, C, δ, _, hp, h₁, he⟩ := h
  refine ⟨v, hv, transferSeries.summable_of_geometric hp.le h₁ (C := C) ?_⟩
  have eq (n : ℕ) : (L ^ n) v = L^[n] v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, iterate_succ_apply']
  exact fun n => (congrArg norm (eq n)).trans_le (he n)

namespace VerticalData

variable {Γ X Y Z d : Type*} [Group Γ] [AddAction V X] (D : VerticalData Γ X Y V)
    [FiniteDimensional ℝ V] [Nontrivial V]
    {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace Y] [ChartedSpace H Y] [TopologicalSpace Z] [ChartedSpace G Z]
    [Fintype d] [Nonempty d] [I.Boundaryless]

/-- The continuous nonsmooth transfer with smooth defect in Section 6.
The lattice is presented in coordinates by the fibers of `p`, and `u`
projects the original base to its toral factor. -/
theorem hyperbolic_transfer {g : Γ} {B : Y ≃ₜ Y} {A : Z ≃ₜ Z}
    (hsm : ContMDiff I I ∞ B) (hL : OffUnitCircle (D.L g).toLinearMap)
    {u : Y → Z} (hu : IsSubmersion I J ∞ u) (hu' : Surjective u) (hB : Semiconj u B A)
    {p : (d → ℝ) → Z} (hp : IsSubmersion 𝓘(ℝ, d → ℝ) J ∞ p) (hsurj : Surjective p)
    (hlat : ∀ x y, p x = p y ↔ ∀ i, ∃ z : ℤ, x i - y i = z)
    {T : (d → ℝ) ≃L[ℝ] (d → ℝ)} (hT : Semiconj p T A)
    (hgap : OffUnitCircle T.toLinearEquiv.toLinearMap) :
    ∃ η ψ : Y → V, Continuous η ∧ ¬ContMDiff I 𝓘(ℝ, V) ∞ η ∧
      ContMDiff I 𝓘(ℝ, V) ∞ ψ ∧ ∀ y, η (B y) - D.L g (η y) = ψ y := by
  have hper (x : d → ℝ) : p x = p 0 ↔ ∀ i, ∃ z : ℤ, x i = z := by
    simpa only [Pi.zero_apply, sub_zero] using hlat x 0
  obtain ⟨hforward, hbackward⟩ := torus_contracting_both hT hper hgap
  have hmul : (D.L g⁻¹).toLinearMap * (D.L g).toLinearMap = 1 := by
    apply LinearMap.ext
    intro v
    change D.L g⁻¹ (D.L g v) = v
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rcases contracting_or_inverse hmul hL with h | h
  · obtain ⟨v, hv, hs⟩ := summable_vector (L := D.L g) h
    obtain ⟨x, hx, C, δ, hC, hδ, hδ₁, hc⟩ := hforward
    exact D.transfer_of_torus_factor hv hs hu hu' hB hp hsurj hlat hT hx hC hδ hδ₁ hc
  · obtain ⟨v, hv, hs⟩ := summable_vector (L := D.L g⁻¹) h
    obtain ⟨x, hx, C, δ, hC, hδ, hδ₁, hc⟩ := hbackward
    have hb := hB.inverses_right B.apply_symm_apply A.symm_apply_apply
    have ht := hT.inverses_right T.apply_symm_apply A.symm_apply_apply
    obtain ⟨η, ψ, hη, hn, hψ, he⟩ := D.transfer_of_torus_factor hv hs hu hu' hb hp hsurj
      hlat ht hx hC hδ hδ₁ hc
    refine ⟨η, fun y => -(D.L g (ψ (B y))), hη, hn,
      ((D.L g).contMDiff.comp (hψ.comp hsm)).neg, fun y => ?_⟩
    dsimp only
    rw [← he, B.symm_apply_apply, map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
      map_one, one_apply_eq_self, neg_sub]

end VerticalData

end SmoothDynamics.RankOne
