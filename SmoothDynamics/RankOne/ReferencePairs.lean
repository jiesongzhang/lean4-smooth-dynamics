/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HomogeneousBoxes
import SmoothDynamics.RankOne.UniformLinear

/-!
# Pair estimates on an embedded manifold

Fix an embedding of the ambient manifold into a normed space and
project the reference plaque to linear coordinates. A uniform family
of smooth changes of origin into the ambient space supplies both
smooth transported parametrizations and bounds for short translations
on the reference plaque. Only the spatial parameters are differentiated.
-/

@[expose] public section

open Filter Function Manifold Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {G M E H Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {R : RightTranslations G M} {N C : Subgroup G} {q : M → Y} {x : M}
    {B D : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The comparison from a fixed reference plaque to all other plaques
over the same point of the base, in ambient coordinates. -/
def UniformPairs (R : RightTranslations G M) (q : M → Y) (x : M)
    (a : M → B) (h : OpenPartialHomeomorph C D) : Prop :=
  UniformlySmooth fun y : {y | q y = q x} ↦ fun t : D ↦
    a (R.act (h.symm (h 1 + t) : G) y.1)

namespace UniformPairs

variable {a : M → B} {h : OpenPartialHomeomorph C D}

omit [TopologicalSpace M] in
/-- Compare with origins obtained by short translations in the kernel.
The resulting family stays in the reference chart after shrinking. -/
theorem shortTranslations (hp : UniformPairs R q x a h) (h₀ : (1 : C) ∈ h.source)
    (hf : ∀ g ∈ N, q (R.act g x) = q x)
    (L : B →L[ℝ] D) (hl : ∀ᶠ c : C in 𝓝 1, L (a (R.act c x)) = h c) :
    ShortTranslations (N.comap C.subtype) h := by
  let K := N.comap C.subtype
  let F := fun p : K × D ↦ (p.1 : C) * h.symm (h 1 + p.2)
  have ht : ContinuousAt F (1, 0) := by
    refine (continuous_subtype_val.comp continuous_fst).continuousAt.mul
      (h.symm.continuousAt ?_ |>.comp (f := fun p : K × D ↦ h 1 + p.2) (x := (1, 0))
        (continuous_const.add continuous_snd).continuousAt)
    simpa only [add_zero, h.symm_source] using h.map_source h₀
  have hz : F (1, 0) = 1 := by simp [F, h.left_inv h₀]
  obtain ⟨W, hw, V, hv, he⟩ := mem_nhds_prod_iff.mp
    (show {p | L (a (R.act (F p) x)) = h (F p)} ∈ 𝓝 ((1 : K), (0 : D))
      from ((show Tendsto F (𝓝 (1, 0)) (𝓝 1) from hz ▸ ht.tendsto).eventually hl))
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hv
  let z : W → {y | q y = q x} := fun g ↦
    ⟨R.act ((g.1 : C) : G) x, hf _ g.1.property⟩
  refine ⟨W, hw, ((UniformlySmooth.reindex hp z).postlinear L).congr ⟨r, hr, ?_⟩⟩
  intro g t hgt
  change L (a (R.act (h.symm (h 1 + t) : G) (R.act ((g.1 : C) : G) x))) = _
  rw [← R.mul]
  exact he (show (g.1, t) ∈ W ×ˢ V from ⟨g.property, hrV hgt⟩)

omit [IsTopologicalGroup G] in
/-- The uniform spatial domain gives a single neighborhood working for
all origins. It suffices that the ambient coordinates admit smooth local
left inverses at the image points. -/
theorem transported (hp : UniformPairs R q x a h) (h₀ : (1 : C) ∈ h.source)
    (ho : ∀ y, Continuous (fun g ↦ R.act g y))
    (ha : ∀ z, ∃ b : B → M, ContMDiffAt 𝓘(ℝ, B) I ∞ b (a z) ∧
      ∀ᶠ p in 𝓝 z, b (a p) = p) :
    ∀ᶠ w in 𝓝 (h 1), ∀ y, q y = q x →
      ContMDiffAt 𝓘(ℝ, D) I ∞ (fun u ↦ R.act (h.symm u : G) y) w := by
  obtain ⟨r, hr, hd, _⟩ := hp
  have ht : Tendsto (fun u ↦ u - h 1) (𝓝 (h 1)) (𝓝 0) := by
    have hs : Continuous (fun u ↦ u - h 1) := continuous_id.sub continuous_const
    simpa only [sub_self] using hs.tendsto (h 1)
  filter_upwards [h.open_target.mem_nhds (h.map_source h₀),
    ht.eventually (ball_mem_nhds (0 : D) hr)] with w hw hwr
  intro y hy
  let f := fun u ↦ R.act (h.symm u : G) y
  have hc : ContinuousAt f w := (ho y).continuousAt.comp
    (continuous_subtype_val.continuousAt.comp (h.continuousAt_symm hw))
  obtain ⟨b, hb, he⟩ := ha (f w)
  have hf : ContDiffAt ℝ ∞ (a ∘ f) w := by
    have hd' := (hd ⟨y, hy⟩).contDiffAt (isOpen_ball.mem_nhds hwr)
    simpa only [Function.comp_def, id_eq, f, add_sub_cancel] using
      hd'.comp w (contDiffAt_id.sub (contDiffAt_const (c := h 1)))
  apply (hb.comp w (contMDiffAt_iff_contDiffAt.mpr hf)).congr_of_eventuallyEq
  exact (hc.tendsto.eventually he).mono fun _ h' ↦ h'.symm

end UniformPairs

/-- In a fixed ambient realization, uniform changes of origin and the
spanning test suffice for all the estimates in the quotient criterion. -/
theorem NeutralEstimates.of_pairs (ho : ∀ y, Continuous (fun g ↦ R.act g y))
    (hf : ∀ x, ∀ g ∈ N, q (R.act g x) = q x) {a : M → B}
    (ha : ∀ z, ∃ b : B → M, ContMDiffAt 𝓘(ℝ, B) I ∞ b (a z) ∧
      ∀ᶠ p in 𝓝 z, b (a p) = p)
    (hp : ∀ x, ∃ (h : OpenPartialHomeomorph C D) (L : B →L[ℝ] D),
      (1 : C) ∈ h.source ∧ (∀ᶠ c : C in 𝓝 1, L (a (R.act c x)) = h c) ∧
      UniformPairs R q x a h ∧ ∀ᶠ w in 𝓝 (h 1), ∀ y, q y = q x →
        NeutralFrameAt I R q x (fun u ↦ (h.symm u : G)) (R.act (h.symm w : G) y) w) :
    NeutralEstimates I R N C q D := by
  intro x
  obtain ⟨h, L, h₀, hl, hu, hs⟩ := hp x
  refine ⟨h, h₀, hu.shortTranslations h₀ (hf x) L hl, ?_⟩
  unfold PlaqueComparisons
  filter_upwards [hu.transported h₀ ho ha, hs] with w hw hw'
  exact fun y hy ↦ ⟨hw y hy, hw' y hy⟩

end SmoothDynamics.RankOne
