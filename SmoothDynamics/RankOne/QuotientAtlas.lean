/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Sections
public import SmoothDynamics.RankOne.MetricQuotient
import all Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# A smooth atlas on the maximal quotient

The input to the gluing argument is local. Each point of the topological
quotient has a transverse coordinate in which the projection is locally
a product projection throughout the preimage of that coordinate patch.
The coordinate changes are not assumed smooth. To compare two coordinates
we lift the first by a local section and project by the second.

The geometric extension of a coordinate from its reference plaque to
the whole preimage is a separate step in Theorem A(ii).
-/

@[expose] public section

open Filter Function Set Manifold
open scoped ContDiff Manifold Topology

namespace SmoothDynamics.RankOne

universe u

variable {E : Type u} {B F H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace Y]
    {I : ModelWithCorners ℝ E H} {q : M → Y}

/-- A transverse chart and local product coordinates above its source.
There is no charted space structure on the quotient in this definition. -/
def ProductPatch (I : ModelWithCorners ℝ E H) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (q : M → Y) (c : OpenPartialHomeomorph Y B) : Prop :=
  ∀ x, q x ∈ c.source → IsSubmersionAtOfComplement F I 𝓘(ℝ, B) ∞ (c ∘ q) x

variable {c d : OpenPartialHomeomorph Y B}

private theorem patch_submersion [ChartedSpace B Y] [IsManifold 𝓘(ℝ, B) ∞ Y]
    (h : ProductPatch I F q c) (hc : Continuous q)
    (hm : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, B) ∞ Y) {x : M} (hx : q x ∈ c.source) :
    IsSubmersionAtOfComplement F I 𝓘(ℝ, B) ∞ q x := by
  have a := h x hx
  have hφ : c.trans a.codChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, B) ∞ Y := by
    obtain ⟨hu, hv⟩ := (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mp hm
    obtain ⟨hf, hg⟩ := (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mp
      a.codChart_mem_maximalAtlas
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    constructor
    · exact hf.comp (hu.mono fun _ ht ↦ ht.1) fun _ ht ↦ ht.2
    · exact hv.comp (hg.mono fun _ ht ↦ ht.1) fun _ ht ↦ ht.2
  exact IsSubmersionAtOfComplement.mk_of_continuousAt (hc.continuousAt) a.equiv
    a.domChart (c.trans a.codChart) a.mem_domChart_source ⟨hx, a.mem_codChart_source⟩
    a.domChart_mem_maximalAtlas hφ a.writtenInCharts

variable [I.Boundaryless]

/-- Smoothness of a transition at any point of overlap. The right
inverse is constructed only near the chosen lift. -/
theorem ProductPatch.transition (h : ProductPatch I F q c) (k : ProductPatch I F q d)
    (hc : Continuous q) (hs : Surjective q) {z : B} (hz : z ∈ c.target)
    (hw : c.symm z ∈ d.source) : ContDiffAt ℝ ∞ (d ∘ c.symm) z := by
  obtain ⟨x, hx⟩ := hs (c.symm z)
  have ha : q x ∈ c.source := hx.symm ▸ c.map_target hz
  have hb : q x ∈ d.source := hx.symm ▸ hw
  obtain ⟨s, h₀, hsm, hinv⟩ := section_through (h x ha).isSubmersionAt
  have he : (c ∘ q) x = z := by rw [comp_apply, hx, c.right_inv hz]
  rw [he] at h₀ hsm hinv
  have hq : Tendsto (q ∘ s) (𝓝 z) (𝓝 (q x)) := by
    rw [← h₀]
    exact (hc.tendsto _).comp hsm.continuousAt
  have hd : ContMDiffAt I 𝓘(ℝ, B) ∞ (d ∘ q) (s z) := by
    rw [h₀]
    exact (k x hb).contMDiffAt
  apply (contMDiffAt_iff_contDiffAt.mp (hd.comp z hsm)).congr_of_eventuallyEq
  filter_upwards [hinv, hq.eventually (c.eventually_left_inverse ha)] with v hv hleft
  exact congrArg d ((congrArg c.symm hv.symm).trans hleft)

/-- The quotient topology admits a smooth atlas in which the original
projection is a submersion. The same complement works on all patches. -/
theorem smooth_quotient_atlas (hc : Continuous q) (hs : Surjective q)
    (p : Y → OpenPartialHomeomorph Y B) (hp : ∀ y, y ∈ (p y).source)
    (h : ∀ y, ProductPatch I F q (p y)) :
    ∃ _ : ChartedSpace B Y, IsManifold 𝓘(ℝ, B) ∞ Y ∧ IsSubmersion I 𝓘(ℝ, B) ∞ q := by
  let a : ChartedSpace B Y := ⟨range p, p, hp, fun y ↦ ⟨y, rfl⟩⟩
  have hm : IsManifold 𝓘(ℝ, B) ∞ Y := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨y, rfl⟩ ⟨w, rfl⟩ z hz
    exact ((h y).transition (h w) hc hs hz.1.1 hz.1.2).contDiffWithinAt
  refine ⟨a, hm, IsSubmersionOfComplement.isSubmersion (F := F) ?_⟩
  unfold IsSubmersionOfComplement
  intro x
  exact patch_submersion (h (q x)) hc (IsManifold.chart_mem_maximalAtlas (q x)) (hp _)

variable {Γ : Type*} [CommGroup Γ] {α : Γ →* Equiv.Perm M} {K : Subgroup Γ}

/-- Starting with a topological maximal quotient and transverse
coordinates, produce a smooth structure on the base, a submersion
and a unique smooth quotient action. -/
theorem IsMaximalFactor.smooth_base (Hq : IsMaximalFactor α K q)
    (ha : ∀ t, ContMDiff I I ∞ (α t))
    (p : Y → OpenPartialHomeomorph Y B) (hp : ∀ y, y ∈ (p y).source)
    (h : ∀ y, ProductPatch I F q (p y)) :
    ∃ _ : ChartedSpace B Y, IsManifold 𝓘(ℝ, B) ∞ Y ∧ IsSubmersion I 𝓘(ℝ, B) ∞ q ∧
      ∃! b : (Γ ⧸ K) →* (Y ≃ₜ Y), (∀ t : Γ, ∀ x, b t (q x) = q (α t x)) ∧
        ∀ t : Γ ⧸ K, ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ (b t) := by
  obtain ⟨a, hm, hs⟩ := smooth_quotient_atlas Hq.quotient.continuous
    Hq.quotient.surjective p hp h
  obtain ⟨b, hb, hu⟩ := Hq.quotient_action fun t ↦ (ha t).continuous
  refine ⟨a, hm, hs, b, ⟨hb, ?_⟩, fun b' h' ↦ hu b' h'.1⟩
  intro t
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
  apply (smooth_iff_precomp hs Hq.quotient.surjective).mpr
  rw [show b (QuotientGroup.mk g) ∘ q = q ∘ α g from funext (hb g)]
  exact hs.contMDiff.comp (ha g)

variable {W G N : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace G]
    {J : ModelWithCorners ℝ W G} [TopologicalSpace N] [ChartedSpace G N]
    [ChartedSpace B Y]

/-- Every smooth invariant observable descends smoothly. -/
theorem IsMaximalFactor.smooth_factor [T2Space N] (Hq : IsMaximalFactor α K q)
    (hs : IsSubmersion I 𝓘(ℝ, B) ∞ q) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hi : ∀ k ∈ K, ∀ x, f (α k x) = f x) :
    ∃! g, ContMDiff 𝓘(ℝ, B) J ∞ g ∧ g ∘ q = f :=
  maximal_smooth (a := fun k : K ↦ α k) hs Hq.quotient.surjective
    (fun x y ↦ (Hq.fibers x y).mpr) hf (fun k ↦ hi k k.property)

/-- Any other smooth presentation, even after finite-index restriction,
agrees with this one up to a unique diffeomorphism over the total space. -/
theorem IsMaximalFactor.unique_smooth_base [CompactSpace M] (Hq : IsMaximalFactor α K q)
    (ha : ∀ t, Continuous (α t)) (hs : IsSubmersion I 𝓘(ℝ, B) ∞ q)
    {K' : Subgroup Γ} (hl : K' ≤ K) (hi : K'.relIndex K ≠ 0)
    {p : M → N} (Hp : IsMaximalFactor α K' p) (hp : IsSubmersion I J ∞ p) :
    ∃! e : Y ≃ₘ⟮𝓘(ℝ, B), J⟯ N, e ∘ q = p := by
  have h := Hq.restrict_finiteIndex ha hl hi
  exact diffeomorph_of_same_fibers hs Hq.quotient.surjective hp Hp.quotient.surjective
    fun x y ↦ (h.fibers x y).symm.trans (Hp.fibers x y)

end SmoothDynamics.RankOne
