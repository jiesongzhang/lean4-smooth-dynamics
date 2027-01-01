/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CharacterTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity

/-!
# Constructing the transfer in lattice coordinates

Assume the abelian factor is presented by a surjective submersion from
a real coordinate space, with integer translates as its fibers. We
choose a coordinate detecting a contracting vector. Its sine descends
smoothly and is primitive on the lattice. This derives all the character
and periodicity hypotheses used in the transfer series.

The second theorem pulls the result back along a surjective submersion
onto the abelian factor. Local sections suffice. There is no need to
make a global choice of representatives in the original nilmanifold.
-/

@[expose] public section

open Function Manifold Real Set
open scoped ContDiff

namespace SmoothDynamics.RankOne.VerticalData

variable {Γ X Y Z V d : Type*} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddAction V X] (D : VerticalData Γ X Y V)
    {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace Y] [ChartedSpace H Y] [TopologicalSpace Z] [ChartedSpace G Z]
    [Fintype d] [CompleteSpace V]

/-- Transfer on a torus, from the fibers of its covering projection and
one nonzero contracting vector for the lifted action. -/
theorem torus_transfer {g : Γ} {A : Y ≃ₜ Y}
    {v : V} (hv : v ≠ 0) (hs : Summable fun n : ℕ => ‖(D.L g ^ n) v‖)
    {p : (d → ℝ) → Y} (hp : IsSubmersion 𝓘(ℝ, d → ℝ) I ∞ p) (hsurj : Surjective p)
    (hlat : ∀ x y, p x = p y ↔ ∀ i, ∃ z : ℤ, x i - y i = z)
    {T : (d → ℝ) ≃L[ℝ] (d → ℝ)} (hT : Semiconj p T A)
    {x : d → ℝ} (hx : x ≠ 0) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hc : ∀ n : ℕ, ‖T^[n] x‖ ≤ C * δ ^ n) :
    ∃ η ψ : Y → V, Continuous η ∧ ¬ContMDiff I 𝓘(ℝ, V) ∞ η ∧
      ContMDiff I 𝓘(ℝ, V) ∞ ψ ∧ ∀ y, η (A y) - D.L g (η y) = ψ y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  let χ : (d → ℝ) →L[ℝ] ℝ := (2 * π) • ContinuousLinearMap.proj i
  have hχ (y : d → ℝ) : χ y = 2 * π * y i := rfl
  have hsm : ContMDiff 𝓘(ℝ, d → ℝ) 𝓘(ℝ) ∞ (sin ∘ χ) :=
    contMDiff_iff_contDiff.mpr (Real.contDiff_sin.comp χ.contDiff)
  have heq (y z : d → ℝ) (hyz : p y = p z) : (sin ∘ χ) y = (sin ∘ χ) z := by
    obtain ⟨a, ha⟩ := (hlat y z).mp hyz i
    have he : χ y = χ z + a * (2 * π) := by
      rw [hχ, hχ, ← ha, mul_comm (y i - z i), ← mul_add, add_sub_cancel]
    rw [comp_apply, comp_apply, he, sin_add_int_mul_two_pi]
  obtain ⟨f, ⟨hf, he⟩, _⟩ := existsUnique_smooth_descend hp hsurj hsm heq
  let P := {y | p y = p 0}
  have hper (y : d → ℝ) : T y ∈ P ↔ y ∈ P := by
    change p (T y) = p 0 ↔ p y = p 0
    have h0 : p 0 = A (p 0) := by simpa only [map_zero] using hT 0
    rw [hT, h0, A.injective.eq_iff, ← h0]
  have hlat' (y : d → ℝ) : y ∈ P ↔ ∀ j, ∃ a : ℤ, y j = a := by
    simpa only [P, mem_ofPred_eq, Pi.zero_apply, sub_zero] using hlat y 0
  refine D.nonsmooth_transfer_of_character hv hs (u := id) continuous_id (A := A)
    (fun _ => rfl) hp.contMDiff hsurj hT hf.continuous hf (χ := χ) (fun y => congrFun he y)
    (P := P) (fun y => (hper y).mpr) ?_ ?_ ?_ (s := Icc (0 : d → ℝ) 1)
    isCompact_Icc ?_ (x := x) ?_ hC hδ hδ₁ hc
  · intro y hy
    refine ⟨T.symm y, (hper _).mp ?_, T.apply_symm_apply _⟩
    rwa [T.apply_symm_apply]
  · intro y hy
    obtain ⟨a, ha⟩ := (hlat' y).mp hy i
    exact ⟨a, by rw [hχ, ha, mul_comm]⟩
  · exact ⟨1, (hlat' _).mpr (fun _ => ⟨1, by simp⟩), by rw [hχ, Pi.one_apply, mul_one]⟩
  · intro y
    refine ⟨fun j => -(⌊y j⌋ : ℝ), (hlat' _).mpr (fun j => ⟨-⌊y j⌋, by simp⟩), ?_⟩
    exact ⟨fun j => Int.fract_nonneg (y j), fun j => (Int.fract_lt_one (y j)).le⟩
  · rw [hχ]
    exact mul_ne_zero (by positivity) hi

/-- A quotient of the base can itself be used to select translations. -/
def over (u : Y → Z) : VerticalData Γ X Z V where
  ρ := D.ρ
  q := u ∘ D.q
  L := D.L
  vertical v x := congrArg u (D.vertical v x)
  covariance := D.covariance

/-- Transfer on the original base, obtained from its toral factor.
Nonsmoothness descends by local sections of the abelianization. -/
theorem transfer_of_torus_factor [I.Boundaryless] {g : Γ} {B : Y → Y} {A : Z ≃ₜ Z}
    {v : V} (hv : v ≠ 0) (hs : Summable fun n : ℕ => ‖(D.L g ^ n) v‖)
    {u : Y → Z} (hu : IsSubmersion I J ∞ u) (hu' : Surjective u) (hB : Semiconj u B A)
    {p : (d → ℝ) → Z} (hp : IsSubmersion 𝓘(ℝ, d → ℝ) J ∞ p) (hsurj : Surjective p)
    (hlat : ∀ x y, p x = p y ↔ ∀ i, ∃ z : ℤ, x i - y i = z)
    {T : (d → ℝ) ≃L[ℝ] (d → ℝ)} (hT : Semiconj p T A)
    {x : d → ℝ} (hx : x ≠ 0) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hc : ∀ n : ℕ, ‖T^[n] x‖ ≤ C * δ ^ n) :
    ∃ η ψ : Y → V, Continuous η ∧ ¬ContMDiff I 𝓘(ℝ, V) ∞ η ∧
      ContMDiff I 𝓘(ℝ, V) ∞ ψ ∧ ∀ y, η (B y) - D.L g (η y) = ψ y := by
  obtain ⟨η, ψ, hη, hn, hψ, he⟩ :=
    (D.over u).torus_transfer (g := g) hv hs hp hsurj hlat hT hx hC hδ hδ₁ hc
  refine ⟨η ∘ u, ψ ∘ u, hη.comp hu.contMDiff.continuous,
    fun h => hn ((smooth_iff_precomp hu hu').mpr h), hψ.comp hu.contMDiff, fun y => ?_⟩
  rw [comp_apply, hB]
  exact he (u y)

end SmoothDynamics.RankOne.VerticalData
