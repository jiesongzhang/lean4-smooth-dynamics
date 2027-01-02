/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Product boxes in exponential coordinates

If the kernel and neutral subspaces span, the kernel contains a
complement to the neutral subspace. Multiplying the two subspaces in
exponential coordinates has derivative the addition isomorphism at
zero. This gives one product box in the group, independent of the point
of the homogeneous space.
-/

@[expose] public section

open Filter Function Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {J T A : Submodule ℝ L}

/-- Choose a complement inside the kernel. -/
theorem complement_in_kernel (h : J ⊔ T = ⊤) :
    ∃ A : Submodule ℝ L, A ≤ J ∧ IsCompl A T := by
  obtain ⟨A, hd, hs⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (show T ⊓ J ≤ J from inf_le_right)
  have ha : A ≤ J := hs ▸ le_sup_right
  refine ⟨A, ha, ?_, ?_⟩
  · exact disjoint_iff.mpr (by
      rw [← hd.symm.eq_bot, ← inf_assoc, inf_right_comm, inf_eq_left.mpr ha])
  · rw [codisjoint_iff]
    calc
      A ⊔ T = A ⊔ (T ⊓ J ⊔ T) := by rw [sup_eq_right.mpr (show T ⊓ J ≤ T from inf_le_left)]
      _ = ⊤ := by rw [← sup_assoc, sup_comm A, hs, h]

variable [FiniteDimensional ℝ L]

private theorem smooth_product_box {m : L × L → L}
    (hm : ContDiffAt ℝ 1 m 0)
    (hl : ∀ x, m (x, 0) = x) (hr : ∀ x, m (0, x) = x) (h : IsCompl A T) :
    ∃ φ : OpenPartialHomeomorph (A × T) L, 0 ∈ φ.source ∧
      ∀ b : A × T, φ b = m (b.1, b.2) := by
  let k := A.subtypeL.prodMap T.subtypeL
  let f := m ∘ k
  have hk : k 0 = 0 := map_zero k
  have hm' : ContDiffAt ℝ 1 m (k 0) := by rwa [hk]
  have hf : ContDiffAt ℝ 1 f 0 := hm'.comp _ k.contDiff.contDiffAt
  have h₁ (x : A) : fderiv ℝ f 0 (x, 0) = x := by
    let l := ContinuousLinearMap.inl ℝ A T
    have he : f ∘ l = A.subtypeL := funext fun y ↦ hl y
    have hh := fderiv_comp 0 (show DifferentiableAt ℝ f (l 0) by
      rw [map_zero]
      exact hf.differentiableAt one_ne_zero) l.differentiableAt
    rw [he, A.subtypeL.fderiv, map_zero, l.fderiv] at hh
    exact (DFunLike.congr_fun hh x).symm
  have h₂ (x : T) : fderiv ℝ f 0 (0, x) = x := by
    let l := ContinuousLinearMap.inr ℝ A T
    have he : f ∘ l = T.subtypeL := funext fun y ↦ hr y
    have hh := fderiv_comp 0 (show DifferentiableAt ℝ f (l 0) by
      rw [map_zero]
      exact hf.differentiableAt one_ne_zero) l.differentiableAt
    rw [he, T.subtypeL.fderiv, map_zero, l.fderiv] at hh
    exact (DFunLike.congr_fun hh x).symm
  let B := (A.prodEquivOfIsCompl T h).toContinuousLinearEquiv
  have heq : fderiv ℝ f 0 = B.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    rintro ⟨a, t⟩
    change fderiv ℝ f 0 (a, t) = (a : L) + t
    rw [← h₁, ← h₂, ← map_add]
    simp
  have hd : HasFDerivAt f B.toContinuousLinearMap 0 := by
    rw [← heq]
    exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  let := FiniteDimensional.completeSpace ℝ (A × T)
  exact ⟨hf.toOpenPartialHomeomorph f hd one_ne_zero,
    hf.mem_toOpenPartialHomeomorph_source hd one_ne_zero, fun _ ↦ rfl⟩

variable {G : Type*} [Group G] [TopologicalSpace G] (e : L ≃ₜ G)
    {C : Subgroup G}

/-- A product chart of the group from two complementary linear spaces.
Only differentiability of the group law of class one at zero is used. -/
theorem exponential_product_chart (h₀ : e 0 = 1)
    (hm : ContDiffAt ℝ 1 (fun p : L × L ↦ e.symm (e p.1 * e p.2)) 0)
    (hC : ∀ v, e v ∈ C ↔ v ∈ T) (h : IsCompl A T) :
    ∃ φ : OpenPartialHomeomorph (A × C) G, (0, (1 : C)) ∈ φ.source ∧ φ (0, 1) = 1 ∧
      ∀ b : A × C, φ b = e b.1 * b.2 := by
  obtain ⟨ψ, hψ, hs⟩ := smooth_product_box hm (by simp [h₀]) (by simp [h₀]) h
  let u : T ≃ₜ C := e.subtype fun v ↦ (hC v).symm
  have hu (v : T) : (u v : G) = e v := rfl
  have hu₀ : u 0 = 1 := Subtype.ext h₀
  let k := (Homeomorph.refl A).prodCongr u.symm
  let φ := (k.toOpenPartialHomeomorph.trans ψ).trans e.toOpenPartialHomeomorph
  have hφ (b : A × C) : φ b = e b.1 * b.2 := by
    change e (ψ (b.1, u.symm b.2)) = e b.1 * b.2
    rw [hs, e.apply_symm_apply, ← hu, u.apply_symm_apply]
  refine ⟨φ, ⟨⟨trivial, ?_⟩, trivial⟩, ?_, hφ⟩
  · change ((0 : A), u.symm 1) ∈ ψ.source
    rw [← hu₀, u.symm_apply_apply]
    exact hψ
  · rw [hφ]
    simp [h₀]

end SmoothDynamics.RankOne
