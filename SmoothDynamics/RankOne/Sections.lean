/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Descent
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Descent along a smooth submersion

In a submersion chart fix the complementary coordinate at its value at
the center. This produces smooth local sections, through any chosen point,
and gives a smooth descent criterion. Only the total space needs to be
without boundary for the section argument.
-/

@[expose] public section

open Filter Function Manifold
open scoped Topology ContDiff

namespace SmoothDynamics.RankOne

variable {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {q : M → N} {x : M}

/-- A submersion from a manifold without boundary has a local right
inverse through any given point. Its values away from the germ are arbitrary. -/
theorem section_through [I.Boundaryless] (h : IsSubmersionAt I J ∞ q x) :
    ∃ s : N → M, s (q x) = x ∧ ContMDiffAt J I ∞ s (q x) ∧
      ∀ᶠ y in 𝓝 (q x), q (s y) = y := by
  let e := h.domChart.extend I
  let b := h.codChart.extend J
  have hes : e.source = h.domChart.source := h.domChart.extend_source (I := I)
  have hbs : b.source = h.codChart.source := h.codChart.extend_source (I := J)
  have hx : x ∈ e.source := by
    rw [hes]
    exact h.mem_domChart_source
  have hx' := e.map_source hx
  have hc : ContMDiffAt J 𝓘(ℝ, F) ∞ b (q x) :=
    OpenPartialHomeomorph.contMDiffAt_extend h.codChart_mem_maximalAtlas h.mem_codChart_source
  let lift : F → E := fun t ↦ h.equiv.symm (t, (h.equiv (e x)).2)
  have hl : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ lift := by
    rw [contMDiff_iff_contDiff]
    have hp : ContDiff ℝ ∞ (fun t : F ↦ (t, (h.equiv (e x)).2)) :=
      contDiff_id.prodMk contDiff_const
    exact h.equiv.symm.contDiff.comp hp
  have hlb : ContMDiffAt J 𝓘(ℝ, E) ∞ (lift ∘ b) (q x) :=
    (hl (b (q x))).comp (q x) hc
  have hb : b (q x) = (h.equiv (e x)).1 := by
    have hw : b (q (e.symm (e x))) = (h.equiv (e x)).1 := h.writtenInCharts hx'
    rwa [e.left_inv hx] at hw
  have hcenter : (lift ∘ b) (q x) = e x := by
    change h.equiv.symm (b (q x), (h.equiv (e x)).2) = e x
    rw [hb]
    exact h.equiv.symm_apply_apply (e x)
  have hnb : e.target ∈ 𝓝 ((lift ∘ b) (q x)) := by
    rw [hcenter]
    exact (h.domChart.isOpen_extend_target (I := I)).mem_nhds hx'
  have hs : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.extend_target']
    exact contMDiffOn_extend_symm h.domChart_mem_maximalAtlas
  refine ⟨e.symm ∘ lift ∘ b, ?_, (hs.contMDiffAt hnb).comp (q x) hlb, ?_⟩
  · exact (congrArg e.symm hcenter).trans (e.left_inv hx)
  have hnb' : b.source ∈ 𝓝 (q x) := by
    rw [hbs]
    exact h.codChart.open_source.mem_nhds h.mem_codChart_source
  filter_upwards [hlb.continuousAt.preimage_mem_nhds hnb, hnb'] with y h₁ h₂
  have hm : lift (b y) ∈ e.target := h₁
  have hs₁ : q (e.symm (lift (b y))) ∈ b.source := by
    have h₃ : e.symm (lift (b y)) ∈ e.source := e.map_target hm
    rw [hes] at h₃
    rw [hbs]
    exact h.source_subset_preimage_source h₃
  apply b.injOn hs₁ h₂
  have heq : b (q (e.symm (lift (b y)))) = (h.equiv (lift (b y))).1 :=
    h.writtenInCharts hm
  exact heq.trans (congrArg Prod.fst (h.equiv.apply_symm_apply (b y, (h.equiv (e x)).2)))

/-- A local section through every point makes the map open. -/
theorem submersion_open [I.Boundaryless] (h : IsSubmersion I J ∞ q) : IsOpenMap q := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hsm, he⟩ := section_through (h.isSubmersionAt x)
  have hsx : s (q x) ∈ U := by
    rw [hs]
    exact hx
  have hpre := hsm.continuousAt.preimage_mem_nhds (hU.mem_nhds hsx)
  filter_upwards [hpre, he] with y hy hy'
  exact ⟨s y, hy, hy'⟩

/-- In particular, a surjective submersion gives the quotient topology. -/
theorem submersion_quotient [I.Boundaryless] (h : IsSubmersion I J ∞ q)
    (hq : Surjective q) : Topology.IsQuotientMap q :=
  (submersion_open h).isQuotientMap h.contMDiff.continuous hq

variable {L D Z : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace D] {K : ModelWithCorners ℝ L D}
  [TopologicalSpace Z] [ChartedSpace D Z]

/-- Smoothness can be checked after precomposition with a surjective
submersion. -/
theorem smooth_iff_precomp [I.Boundaryless] (h : IsSubmersion I J ∞ q)
    (hq : Surjective q) {f : N → Z} :
    ContMDiff J K ∞ f ↔ ContMDiff I K ∞ (f ∘ q) := by
  refine ⟨fun hf ↦ hf.comp h.contMDiff, ?_⟩
  intro hf y
  obtain ⟨x, rfl⟩ := hq y
  obtain ⟨s, _, hs, he⟩ := section_through (h.isSubmersionAt x)
  refine ((hf (s (q x))).comp (q x) hs).congr_of_eventuallyEq ?_
  filter_upwards [he] with z hz
  exact congrArg f hz.symm

/-- Smooth descent of a map constant on the fibers of a submersion. -/
theorem existsUnique_smooth_descend [I.Boundaryless] (h : IsSubmersion I J ∞ q)
    (hq : Surjective q) {f : M → Z} (hf : ContMDiff I K ∞ f)
    (he : ∀ u v, q u = q v → f u = f v) :
    ∃! g : N → Z, ContMDiff J K ∞ g ∧ g ∘ q = f := by
  obtain ⟨g, hg, hu⟩ := existsUnique_descend hq he
  refine ⟨g, ⟨(smooth_iff_precomp (K := K) (f := g) h hq).mpr ?_, hg⟩, fun k hk ↦ hu k hk.2⟩
  rw [hg]
  exact hf

/-- The same inclusion of fibers in the closed orbit relation suffices
for both continuous and smooth descent. -/
theorem maximal_smooth [I.Boundaryless] [T2Space Z] {Γ : Type*} {a : Γ → M → M}
    (h : IsSubmersion I J ∞ q) (hq : Surjective q)
    (hrel : ∀ u v, q u = q v → OrbitRelated a u v)
    {f : M → Z} (hf : ContMDiff I K ∞ f) (hi : ∀ t u, f (a t u) = f u) :
    ∃! g : N → Z, ContMDiff J K ∞ g ∧ g ∘ q = f :=
  existsUnique_smooth_descend h hq hf fun u v huv ↦
    (hrel u v huv).eq_of_invariant hf.continuous hi

/-- Two smooth submersions with the same fibers determine the same
smooth base up to a unique diffeomorphism. -/
theorem diffeomorph_of_same_fibers [I.Boundaryless]
    (h : IsSubmersion I J ∞ q) (hq : Surjective q) {p : M → Z}
    (k : IsSubmersion I K ∞ p) (hp : Surjective p)
    (he : ∀ u v, q u = q v ↔ p u = p v) :
    ∃! e : N ≃ₘ⟮J, K⟯ Z, e ∘ q = p := by
  obtain ⟨f, ⟨hf, hfq⟩, uf⟩ :=
    existsUnique_smooth_descend h hq k.contMDiff (fun u v ↦ (he u v).mp)
  obtain ⟨g, ⟨hg, hgp⟩, _⟩ :=
    existsUnique_smooth_descend k hp h.contMDiff (fun u v ↦ (he u v).mpr)
  have h₁ : LeftInverse g f := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    rw [show f (q x) = p x from congrFun hfq x]
    exact congrFun hgp x
  have h₂ : RightInverse g f := by
    intro y
    obtain ⟨x, rfl⟩ := hp y
    rw [show g (p x) = q x from congrFun hgp x]
    exact congrFun hfq x
  let e : N ≃ₘ⟮J, K⟯ Z :=
    { toEquiv := ⟨f, g, h₁, h₂⟩
      contMDiff_toFun := hf
      contMDiff_invFun := hg }
  refine ⟨e, hfq, fun e' he' ↦ ?_⟩
  exact Diffeomorph.ext fun y ↦ congrFun (uf e' ⟨e'.contMDiff, he'⟩) y

end SmoothDynamics.RankOne
