/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.OrbitChart

/-!
# Comparing two neutral plaques

Two local returns have smooth fixed sections. A continuous comparison
intertwining the returns carries one section to the other by local
uniqueness. Equivariance under the vertical action then gives the
product formula. Smoothness is tested only on the base.

The result concerns one pair of plaques at one point. Uniform estimates
across plaques and passage to joint smoothness on the manifold are
separate problems.
-/

@[expose] public section

open Function Set Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {Y Z V : Type*} [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [NormedAddCommGroup V]
    {T : Y × V → V} {S : V × (Y × V) → V} {T' : Z × V → V} {S' : V × (Z × V) → V}
    {H : Y × V → Z × V} {b : Y → Z}

/-- Identities of germs at the chosen origins. No smoothness of the
comparison is assumed. -/
structure PlaqueComparison (T : Y × V → V) (S : V × (Y × V) → V)
    (T' : Z × V → V) (S' : V × (Z × V) → V) (H : Y × V → Z × V) (b : Y → Z) : Prop where
  continuous : ContinuousAt H 0
  zero : H 0 = 0
  base : ∀ᶠ z in 𝓝 (0 : Y × V), (H z).1 = b z.1
  intertwines : ∀ᶠ z in 𝓝 (0 : Y × V), H (z.1, T z) = ((H z).1, T' (H z))
  moves : ∀ᶠ u in 𝓝 (0 : V × (Y × V)), H (u.2.1, S u) = ((H u.2).1, S' (u.1, H u.2))

namespace PlaqueComparison

variable (h : PlaqueComparison T S T' S' H b)

include h

theorem base_zero : b 0 = 0 := by
  have hb := h.base.self_of_nhds
  rw [h.zero] at hb
  exact hb.symm

/-- A continuous comparison maps the fixed section to the fixed section. -/
theorem maps_section {s : Y → V} {t : Z → V}
    (h0 : s 0 = 0) (hs : ContinuousAt s 0)
    (hf : ∀ᶠ y in 𝓝 (0 : Y), T (y, s y) = s y)
    (hu : ∀ᶠ z in 𝓝 (0 : Z × V), T' z = z.2 → z.2 = t z.1) :
    ∀ᶠ y in 𝓝 (0 : Y), H (y, s y) = (b y, t (b y)) := by
  have hc : Tendsto (fun y : Y ↦ (y, s y)) (𝓝 0) (𝓝 0) := by
    have he : ((0 : Y), s 0) = (0 : Y × V) := Prod.ext rfl h0
    have hk : ContinuousAt (fun y : Y ↦ (y, s y)) 0 := continuousAt_id.prodMk hs
    have hx : Tendsto (fun y : Y ↦ (y, s y)) (𝓝 0) (𝓝 (0, s 0)) := hk
    rw [he] at hx
    exact hx
  have hd : Tendsto H (𝓝 0) (𝓝 0) := by simpa only [h.zero] using h.continuous.tendsto
  filter_upwards [hf, hc.eventually h.base, hc.eventually h.intertwines,
    hc.eventually (hd.eventually hu)] with y hy hb hi hh
  change H (y, T (y, s y)) = ((H (y, s y)).1, T' (H (y, s y))) at hi
  rw [hy] at hi
  have ha : (H (y, s y)).2 = t (H (y, s y)).1 := hh (congrArg Prod.snd hi.symm)
  exact Prod.ext hb (ha.trans (congrArg t hb))

/-- The marked vertical parameter does not change. -/
theorem product_formula {s : Y → V} {t : Z → V}
    (h0 : s 0 = 0) (hs : ContinuousAt s 0)
    (hf : ∀ᶠ y in 𝓝 (0 : Y), T (y, s y) = s y)
    (hu : ∀ᶠ z in 𝓝 (0 : Z × V), T' z = z.2 → z.2 = t z.1) :
    ∀ᶠ z in 𝓝 (0 : Y × V),
      H (z.1, S (z.2, z.1, s z.1)) = (b z.1, S' (z.2, b z.1, t (b z.1))) := by
  have ht : Tendsto (fun z : Y × V ↦ (z.2, z.1, s z.1)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : Y × V ↦ (z.2, z.1, s z.1)) 0 :=
      continuousAt_snd.prodMk (continuousAt_fst.prodMk
        (hs.comp (f := Prod.fst) continuousAt_fst))
    simpa only [Prod.fst_zero, Prod.snd_zero, h0, Prod.mk_zero_zero] using hc.tendsto
  have hy : Tendsto Prod.fst (𝓝 (0 : Y × V)) (𝓝 0) := continuousAt_fst
  filter_upwards [ht.eventually h.moves, hy.eventually (h.maps_section h0 hs hf hu)]
    with z hmove hfix
  change H (z.1, S (z.2, z.1, s z.1)) =
    ((H (z.1, s z.1)).1, S' (z.2, H (z.1, s z.1))) at hmove
  rw [hfix] at hmove
  exact hmove

variable [NormedSpace ℝ Y] [NormedSpace ℝ Z] [NormedSpace ℝ V]

/-- Descent along a smooth local section in the given coordinates. -/
theorem base_smooth (hc : ContDiffAt ℝ ∞ H 0) : ContDiffAt ℝ ∞ b 0 := by
  have hh : ContDiffAt ℝ ∞ (fun y : Y ↦ (H (y, 0)).1) 0 :=
    (hc.comp (0 : Y) (contDiffAt_id.prodMk contDiffAt_const)).fst
  refine hh.congr_of_eventuallyEq ?_
  have ht : Tendsto (fun y : Y ↦ (y, (0 : V))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  exact (ht.eventually h.base).mono fun _ he ↦ he.symm

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ V]
    {B B' : V →L[ℝ] V}

/-- Local form of the comparison argument in Section 6.1. Smoothness
of the marked comparison at the center is equivalent to smoothness of
the comparison on the base. -/
theorem smooth_iff (A : VerticalReturn T S B) (A' : VerticalReturn T' S' B') :
    ContDiffAt ℝ ∞ H 0 ↔ ContDiffAt ℝ ∞ b 0 := by
  refine ⟨h.base_smooth, fun hb ↦ ?_⟩
  obtain ⟨s, e, hz, hs, hf, _, hsource, hform, he, _, hi⟩ := A.chart
  obtain ⟨t, d, _, _, _, hu, _, hform', _, hd, _⟩ := A'.chart
  let P := fun z : Y × V ↦ (b z.1, z.2)
  have hp : ContDiffAt ℝ ∞ P 0 :=
    (hb.comp (f := Prod.fst) (0 : Y × V) contDiffAt_fst).prodMk contDiffAt_snd
  have hp0 : P 0 = 0 := Prod.ext h.base_zero rfl
  have he0 : e.symm 0 = 0 := (congrArg e.symm he.symm).trans (e.left_inv hsource)
  have hh : ContDiffAt ℝ ∞ (d ∘ P ∘ e.symm) 0 := by
    have h1 : ContDiffAt ℝ ∞ P (e.symm 0) := he0.symm ▸ hp
    have h2 : ContDiffAt ℝ ∞ d ((P ∘ e.symm) 0) := by rw [comp_apply, he0, hp0]; exact hd
    exact h2.comp _ (h1.comp _ hi)
  refine hh.congr_of_eventuallyEq ?_
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa only [he0] using hi.continuousAt.tendsto
  have htarget : (0 : Y × V) ∈ e.target := he ▸ e.map_source hsource
  filter_upwards [ht.eventually (h.product_formula hz hs.continuousAt hf hu),
    e.open_target.mem_nhds htarget] with z hformula hmem
  have heq : H (e (e.symm z)) = d (P (e.symm z)) := by
    rw [hform, hform']
    exact hformula
  rw [e.right_inv hmem] at heq
  exact heq

end PlaqueComparison

end SmoothDynamics.RankOne
