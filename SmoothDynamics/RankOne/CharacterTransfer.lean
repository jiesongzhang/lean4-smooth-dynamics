/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.DeformationTheorem
public import SmoothDynamics.RankOne.PrimitiveFrequency
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# A transfer from one primitive character

The map `u : Y → Z` plays the role of abelianization. A smooth map
`p : E → Y` lifts the coordinates on `Z`. Equivariance and periodicity
are used only after applying `u`, so no global section of an abelian
quotient is needed. Given a primitive character on these coordinates
and a contracting vector on which its frequency is nonzero, the theorem
constructs the entire family of pulled-back phases, derives the growth
and separation estimates, and produces the nonsmooth transfer.
-/

@[expose] public section

open Function Filter Manifold Real
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne.VerticalData

variable {Γ X Y Z V : Type*} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddAction V X] (D : VerticalData Γ X Y V) [CompleteSpace V]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace Y] [ChartedSpace G Y]
    [TopologicalSpace Z]

/-- One primitive sine on the abelian factor suffices. A summable orbit
of `D.L g` supplies the coefficients and a contracting vector of `T`
forces exponential growth of the pulled-back frequencies. -/
theorem nonsmooth_transfer_of_character {g : Γ} {B : Y → Y}
    {v : V} (hv : v ≠ 0) (hs : Summable fun n : ℕ => ‖(D.L g ^ n) v‖)
    {u : Y → Z} (hu : Continuous u) {A : Z ≃ₜ Z} (hB : Semiconj u B A)
    {p : E → Y} (hp : ContMDiff 𝓘(ℝ, E) J ∞ p) (hsurj : Surjective (u ∘ p))
    {T : E ≃L[ℝ] E} (hT : Semiconj (u ∘ p) T A)
    {f : Z → ℝ} (hf : Continuous f) (h₀ : ContMDiff J 𝓘(ℝ) ∞ (f ∘ u))
    {χ : E →L[ℝ] ℝ} (hl : ∀ x, f (u (p x)) = sin (χ x))
    {P : Set E} (hm : Set.MapsTo T P P) (ho : Set.SurjOn T P P)
    (hi : ∀ y ∈ P, ∃ z : ℤ, χ y = z * (2 * π)) (hprim : ∃ a ∈ P, χ a = 2 * π)
    {s : Set E} (hcompact : IsCompact s) (hper : ∀ x, ∃ a ∈ P, x + a ∈ s)
    {x : E} (hx : χ x ≠ 0) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hc : ∀ n : ℕ, ‖T^[n] x‖ ≤ C * δ ^ n) :
    ∃ η ψ : Y → V, Continuous η ∧ ¬ContMDiff J 𝓘(ℝ, V) ∞ η ∧
      ContMDiff J 𝓘(ℝ, V) ∞ ψ ∧ ∀ y, η (B y) - D.L g (η y) = ψ y := by
  let φ : ℕ → Y → ℝ := fun n y => f (A.symm^[n] (u y))
  let ξ : ℕ → E →L[ℝ] ℝ := fun n => χ.comp (T.symm.toContinuousLinearMap ^ n)
  have hξ (n : ℕ) (y : E) : ξ (n + 1) (T y) = ξ n y := by
    unfold ξ
    rw [ContinuousLinearMap.comp_apply, pow_succ, mul_apply_eq_comp]
    change χ ((T.symm.toContinuousLinearMap ^ n) (T.symm (T y))) = _
    rw [T.symm_apply_apply, ContinuousLinearMap.comp_apply]
  have hei (n : ℕ) (y : E) : (T.symm.toContinuousLinearMap ^ n) y = T.symm^[n] y := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, iterate_succ_apply, ih]; rfl
  have hphase (n : ℕ) (y : E) : φ n (p y) = sin (ξ n y) := by
    have he := (hT.inverses_right T.apply_symm_apply A.symm_apply_apply).iterate_right n y
    simp only [comp_apply] at he
    unfold φ ξ
    rw [← he, hl, ContinuousLinearMap.comp_apply, hei]
  have ht : Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 0) := by
    apply squeeze_zero_norm hc
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hδ.le hδ₁).const_mul C
  obtain ⟨c, hpos, hg⟩ := Frequency.growth hξ (x := x) hx hC hc
  refine D.nonsmooth_transfer (v := fun n => (D.L g ^ n) v) hs hv ?_
    (φ := φ) ?_ ?_ ?_ h₀ hp (ξ := fun i => ξ (i + 1)) (fun i => hphase (i + 1))
    ?_ hpos hδ hδ₁ ?_ hcompact ?_
  · intro n
    rw [pow_succ', mul_apply_eq_comp]
  · intro n
    exact hf.comp ((A.symm.continuous.iterate n).comp hu)
  · intro n y
    obtain ⟨b, hb⟩ := hsurj (A.symm^[n] (u y))
    unfold φ
    rw [← hb, comp_apply, hl]
    exact abs_sin_le_one _
  · intro n y
    unfold φ
    rw [hB y, iterate_succ_apply, A.symm_apply_apply]
  · intro i j hij
    exact Frequency.separate hξ ho hi hm hprim hx ht (i + 1) (j + 1)
      (fun h => hij (Nat.succ.inj h))
  · intro i
    apply (hg (i + 1)).trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hδ₁.le) hpos.le)
      (norm_nonneg _)
  · intro y
    obtain ⟨a, ha, hsa⟩ := hper y
    refine ⟨a, hsa, fun i z => ?_⟩
    rw [hphase, hphase, Frequency.periodic hξ ho hi _ ha]

end SmoothDynamics.RankOne.VerticalData
