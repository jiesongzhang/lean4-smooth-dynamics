/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NeutralLocalization
public import SmoothDynamics.RankOne.NeutralLogarithm
public import SmoothDynamics.RankOne.NeutralAtlas
public import SmoothDynamics.RankOne.MarkedTranslations
public import Mathlib.Topology.Covering.Quotient

/-!
# The local inputs on a marked homogeneous space

For a discrete lattice the orbit map is a local homeomorphism. A span
condition gives product boxes by the inverse function theorem. The
coordinate and averaging data for neutral translations come from the
ambient exponential chart, leaving local estimates along plaques.
-/

@[expose] public section

open Filter Function Manifold Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {G M E H Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {R : RightTranslations G M} {N C : Subgroup G} {q : M → Y}
    {L D : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

/-- The remaining comparison estimates on short reference plaques.
No coordinate charts of the quotient, product boxes, parameter
derivatives or normal subgroup sections are assumed. -/
def NeutralEstimates (I : ModelWithCorners ℝ E H) (R : RightTranslations G M)
    (N C : Subgroup G) (q : M → Y) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] : Prop :=
  ∀ x, ∃ h : OpenPartialHomeomorph C D, (1 : C) ∈ h.source ∧
    ShortTranslations (N.comap C.subtype) h ∧
    PlaqueComparisons I R q x (fun w ↦ (h.symm w : G)) (h 1)

/-- Local freeness in the marked model gives a product chart at every
lift once the neutral and kernel spaces span. -/
theorem NeutralEstimates.boxes (h : NeutralEstimates I R N C q D)
    (ho : ∀ x, IsLocalHomeomorph (fun g ↦ R.act g x))
    (e : L ≃ₜ G) (h₀ : e 0 = 1) (hi : ∀ v, e (-v) = (e v)⁻¹)
    (hm : ContDiff ℝ ∞ (fun p : L × L ↦ e.symm (e p.1 * e p.2)))
    (hl : ∀ (v : L) (t s : ℝ), e ((t + s) • v) = e (t • v) * e (s • v))
    {J T : Submodule ℝ L} (hN : ∀ v, e v ∈ N ↔ v ∈ J)
    (hC : ∀ v, e v ∈ C ↔ v ∈ T) (hspan : J ⊔ T = ⊤) :
    ∃ A : Submodule ℝ L, HasNeutralBoxes I R N q C A D (NeutralDirections J T) := by
  obtain ⟨A, ha, hac⟩ := complement_in_kernel hspan
  obtain ⟨u, hu, hdiv, hline⟩ := neutral_logarithm e h₀ hi hm hl hN hC
  obtain ⟨φ, hφ, hz, hp⟩ := exponential_product_chart e h₀
    (hm.contDiffAt.of_le (by simp)) hC hac
  refine ⟨A, C.subtype, u, continuous_subtype_val, hu, hdiv, hline, ?_⟩
  intro x
  obtain ⟨ψ, hψ, he⟩ := ho x 1
  let χ := φ.trans ψ
  have hχ : ((0 : A), (1 : C)) ∈ χ.source :=
    ⟨hφ, show φ (0, 1) ∈ ψ.source from hz.symm ▸ hψ⟩
  have heq : ∀ᶠ b : A × C in 𝓝 (0, 1), ∃ n ∈ N, χ b = R.act (n * C.subtype b.2) x := by
    apply Eventually.of_forall
    intro b
    refine ⟨e b.1, (hN _).mpr (ha b.1.property), ?_⟩
    change ψ (φ b) = R.act (e b.1 * b.2) x
    rw [hp, ← he]
  obtain ⟨k, hk, hs, hcmp⟩ := h x
  obtain ⟨B, hb⟩ := neutralBox_of_short_translations u χ 0 hχ heq k hk hs
  refine ⟨B, ?_⟩
  unfold NeutralBox.Comparisons NeutralBox.parameter
  rw [hb]
  exact hcmp

namespace HomogeneousSpace

/-- Conjugating the lattice quotient map by the marking gives a local
homeomorphism for the orbit through every point. -/
theorem marked_orbit_local (Λ : Subgroup G) [DiscreteTopology Λ] (c : G ⧸ Λ ≃ₜ M)
    (x : M) : IsLocalHomeomorph (fun g ↦ (markedTranslations Λ c).act g x) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (c.symm x)
  have hq : IsLocalHomeomorph (QuotientGroup.mk (s := Λ)) :=
    (Λ.isQuotientCoveringMap (isDiscrete_iff_discreteTopology.mpr inferInstance)).isCoveringMap
      |>.isLocalHomeomorph
  have ht := c.isLocalHomeomorph.comp
    (hq.comp ((Homeomorph.inv G).trans (Homeomorph.mulRight u)).isLocalHomeomorph)
  change IsLocalHomeomorph (fun g ↦ c ((translations Λ).act g (c.symm x)))
  rw [← hu]
  exact ht

end HomogeneousSpace

end SmoothDynamics.RankOne
