/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Transverse coordinates for a locally open projection

There is no need to choose a prior continuous section when the projection
is locally open. Its restriction to the slice is locally injective by the
fiber identity, and it remains open because the slice retraction is
continuous. A product chart for the total projection suffices for local
openness on the reference plaque.
-/

@[expose] public section

open Filter Function Set Topology

namespace SmoothDynamics.RankOne

variable {X Y V D : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace V] [TopologicalSpace D]

/-- A continuous quotient with fibers swept out by continuous
transformations is an open map. -/
theorem isOpenMap_of_fiber_actions {ι : Type*} {q : X → Y}
    (hq : IsQuotientMap q) (f : ι → X → X) (hc : ∀ i, Continuous (f i))
    (h : ∀ x y, q x = q y ↔ ∃ i, f i x = y) : IsOpenMap q := by
  intro U hu
  apply hq.isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨y, hy, he⟩
  obtain ⟨i, rfl⟩ := (h x y).mp he.symm
  filter_upwards [(hc i).continuousAt.eventually (hu.mem_nhds hy)] with z hz
  exact ⟨f i z, hz, ((h z _).mpr ⟨i, rfl⟩).symm⟩

/-- An open projection constant in one factor of a local product chart
is locally open as a function of the other factor. -/
theorem local_openness_of_product {q : X → Y} (hq : Continuous q) (ho : IsOpenMap q)
    {e : OpenPartialHomeomorph (D × V) X} {d : D} {v : V} (h : (d, v) ∈ e.source)
    {Q : V → Y} (he : q ∘ e =ᶠ[𝓝 (d, v)] Q ∘ Prod.snd) :
    ∀ᶠ w in 𝓝 v, map Q (𝓝 w) = 𝓝 (Q w) := by
  have hp : Tendsto (fun w ↦ (d, w)) (𝓝 v) (𝓝 (d, v)) :=
    (continuous_const.prodMk continuous_id).tendsto v
  filter_upwards [hp.eventually (e.open_source.mem_nhds h),
    hp.eventually he.eventually_nhds] with w hw he'
  have ht := congrArg (map Q) (isOpenMap_snd.map_nhds_eq
    (continuous_snd.continuousAt (x := (d, w))))
  rw [map_map, ← map_congr he', ← map_map, e.map_nhds_eq hw,
    ho.map_nhds_eq hq.continuousAt] at ht
  exact ht.symm.trans (congrArg nhds he'.self_of_nhds)

private theorem chart_of_open_embedding_germ {f : X → Y} {x : X}
    (ho : ∀ᶠ y in 𝓝 x, map f (𝓝 y) = 𝓝 (f y))
    (hi : ∀ᶠ p : X × X in 𝓝 (x, x), f p.1 = f p.2 → p.1 = p.2) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ ⇑e = f := by
  rw [nhds_prod_eq] at hi
  obtain ⟨S, hs, T, ht, hk⟩ := Filter.mem_prod_iff.mp hi
  obtain ⟨U, hU, hu, hx⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hs ht) ho)
  have hj : InjOn f U := fun a ha b hb ↦
    hk (show (a, b) ∈ S ×ˢ T from ⟨(hU ha).1.1, (hU hb).1.2⟩)
  have hc : ContinuousOn f U := fun _ hy ↦
    (show ContinuousAt f _ from (hU hy).2.le).continuousWithinAt
  have hm : IsOpenMap (U.domRestrict f) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro y
    change 𝓝 (f y) ≤ map (f ∘ Subtype.val) (𝓝 y)
    rw [← map_map, hu.isOpenEmbedding_subtypeVal.map_nhds_eq, (hU y.property).2]
  have : Nonempty X := ⟨x⟩
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict hj.toPartialEquiv hc hm hu, hx, rfl⟩

/-- Restriction to a local transversal gives an open chart of the base. -/
theorem chart_of_open_projection {Q : X → Y} {x : X} {v : V}
    (ho : ∀ᶠ y in 𝓝 x, map Q (𝓝 y) = 𝓝 (Q y)) {L : X → V} {J : V → X}
    (hL : ∀ᶠ y in 𝓝 x, ContinuousAt L y) (hJ : Continuous J)
    (hl : L x = v) (hj : J v = x) (he : L ∘ J =ᶠ[𝓝 v] id)
    (hf : ∀ᶠ p : X × X in 𝓝 (x, x), L p.1 = L p.2 ↔ Q p.1 = Q p.2) :
    ∃ e : OpenPartialHomeomorph V Y, v ∈ e.source ∧ ⇑e = Q ∘ J ∧ e.symm ∘ Q =ᶠ[𝓝 x] L := by
  have ht : Tendsto J (𝓝 v) (𝓝 x) := hj ▸ hJ.tendsto v
  have hs : Tendsto L (𝓝 x) (𝓝 v) := hl ▸ hL.self_of_nhds.tendsto
  have hq : Q =ᶠ[𝓝 x] (Q ∘ J) ∘ L := by
    filter_upwards [hs.eventually he, (tendsto_id.prodMk_nhds (ht.comp hs)).eventually hf]
      with y hy hy' using hy'.mp hy.symm
  suffices h : ∃ e : OpenPartialHomeomorph V Y, v ∈ e.source ∧ ⇑e = Q ∘ J by
    obtain ⟨e, hv, he'⟩ := h
    refine ⟨e, hv, he', ?_⟩
    filter_upwards [hq, hs.eventually (e.open_source.mem_nhds hv)] with y hy hy'
    exact (congrArg e.symm (hy.trans (congrFun he' _).symm)).trans (e.left_inv hy')
  apply chart_of_open_embedding_germ
  · filter_upwards [ht.eventually ho, ht.eventually hq.eventually_nhds, ht.eventually hL, he]
      with w hw hw' hw'' he'
    apply le_antisymm
    · exact (show ContinuousAt Q (J w) from hw.le).comp hJ.continuousAt
    · rw [comp_apply, ← hw, map_congr hw', ← map_map]
      exact map_mono (hw''.tendsto.mono_right (le_of_eq (congrArg nhds he')))
  · have ha : Tendsto (Prod.fst : V × V → V) (𝓝 (v, v)) (𝓝 v) := continuous_fst.tendsto _
    have hb : Tendsto (Prod.snd : V × V → V) (𝓝 (v, v)) (𝓝 v) := continuous_snd.tendsto _
    filter_upwards [ha.eventually he, hb.eventually he,
      ((ht.comp ha).prodMk_nhds (ht.comp hb)).eventually hf] with p hp hp' hf'
    exact fun h ↦ hp.symm.trans ((hf'.mpr h).trans hp')

end SmoothDynamics.RankOne
