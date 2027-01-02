/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.LocalSmoothSlices
public import SmoothDynamics.RankOne.NeutralBox

/-!
# Restricting the action input to a local uniform estimate

In the reference chart it suffices to control short translations on
one common ball. Joint continuity of the values follows from the chart
and group multiplication. The extension lemma then supplies the smooth
family needed for averaging.
-/

@[expose] public section

open Filter Function Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {G C A X : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    {P D : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

/-- The spatial translation estimates on one neighborhood of the identity. -/
def ShortTranslations (H : Subgroup C) (h : OpenPartialHomeomorph C D) : Prop :=
  ∃ W ∈ 𝓝 (1 : H), UniformlySmooth fun g : W ↦ fun t : D ↦
    h ((g.1 : C) * h.symm (h 1 + t))

/-- Extend just the germ of the transported local action. -/
theorem ShortTranslations.smoothSlices {H : Subgroup C} {h : OpenPartialHomeomorph C D}
    (hs : ShortTranslations H h) (h₀ : (1 : C) ∈ h.source) (e : H ≃ₜ P) :
    ∃ S : H → D → D, SmoothSlices S ∧
      ∀ᶠ p : H × D in 𝓝 (1, h 1), S p.1 p.2 = h ((p.1 : C) * h.symm p.2) := by
  let T := fun p : H × D ↦ (p.1 : C) * h.symm p.2
  have ht (p : H × D) (hp : p.2 ∈ h.target) : ContinuousAt T p :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.mul
      ((h.symm.continuousAt hp).comp continuousAt_snd)
  have h₁ : T (1, h 1) ∈ h.source := by
    simpa only [T, Subgroup.coe_one, one_mul, h.left_inv h₀] using h₀
  obtain ⟨W, hw, hu⟩ := hs
  refine smoothSlices_of_uniform_germ e (f := fun g : H ↦ fun w ↦ h ((g : C) * h.symm w))
    ?_ hw hu
  filter_upwards [(ht _ (h.map_source h₀)).eventually (h.open_source.mem_nhds h₁),
    (continuous_snd.tendsto ((1 : H), h 1)).eventually
      (h.open_target.mem_nhds (h.map_source h₀))] with p hp hp'
  exact (h.continuousAt hp).comp (ht p hp')

variable [Group G] [TopologicalSpace A] [TopologicalSpace X] {R : RightTranslations G X}
    {N : Subgroup G} {j : C →* G} {x : X}

/-- The geometric input to a reference box can be entirely local. -/
theorem neutralBox_of_short_translations (e : N.comap j ≃ₜ P)
    (φ : OpenPartialHomeomorph (A × C) X) (a : A) (ha : (a, (1 : C)) ∈ φ.source)
    (hp : ∀ᶠ b : A × C in 𝓝 (a, 1), ∃ n ∈ N, φ b = R.act (n * j b.2) x)
    (h : OpenPartialHomeomorph C D) (h₀ : (1 : C) ∈ h.source)
    (hs : ShortTranslations (N.comap j) h) :
    ∃ B : NeutralBox R N j x A D, B.coord = h := by
  obtain ⟨S, hS, he⟩ := hs.smoothSlices h₀ e
  exact ⟨⟨φ, a, ha, hp, h, h₀, S, hS, he⟩, rfl⟩

end SmoothDynamics.RankOne
