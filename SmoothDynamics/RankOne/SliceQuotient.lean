/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NeutralSlice
public import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Local quotient charts from neutral slices

The transverse coordinate is a smooth submersion. If a topological
quotient admits a continuous local section and its nearby fibers are
the short orbits, the transverse coordinate defines a chart on the
quotient. A smooth lift between two such plaques gives a smooth
transition between the resulting charts.
-/

@[expose] public section

open Filter Function Set Manifold
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem open_preimage_inter {U : Set X} {V : Set Y} {f : X → Y}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ∀ x ∈ U, ContinuousAt f x) :
    IsOpen (U ∩ f ⁻¹' V) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem (hU.mem_nhds hx.1) ((hf x hx.1).preimage_mem_nhds (hV.mem_nhds hx.2))

/-- Continuous inverse germs can be restricted to mutually inverse open patches. -/
theorem chart_of_inverse_germs {f : X → Y} {g : Y → X} {x : X} {y : Y}
    (hx : f x = y)
    (hf : ∀ᶠ t in 𝓝 x, ContinuousAt f t) (hg : ∀ᶠ t in 𝓝 y, ContinuousAt g t)
    (hl : ∀ᶠ t in 𝓝 x, g (f t) = t) (hr : ∀ᶠ t in 𝓝 y, f (g t) = t) :
    ∃ ψ : OpenPartialHomeomorph X Y, x ∈ ψ.source ∧ ⇑ψ = f ∧ ⇑ψ.symm = g := by
  obtain ⟨U, hU, hu, hxu⟩ := mem_nhds_iff.mp (hf.and hl)
  obtain ⟨V, hV, hv, hyv⟩ := mem_nhds_iff.mp (hg.and hr)
  let ψ : OpenPartialHomeomorph X Y :=
    { toFun := f
      invFun := g
      source := U ∩ f ⁻¹' V
      target := V ∩ g ⁻¹' U
      map_source' := fun t ht ↦ ⟨ht.2, show g (f t) ∈ U from (hU ht.1).2.symm ▸ ht.1⟩
      map_target' := fun t ht ↦ ⟨ht.2, show f (g t) ∈ V from (hV ht.1).2.symm ▸ ht.1⟩
      left_inv' := fun _ ht ↦ (hU ht.1).2
      right_inv' := fun _ ht ↦ (hV ht.1).2
      continuousOn_toFun := fun _ ht ↦ (hU ht.1).1.continuousWithinAt
      continuousOn_invFun := fun _ ht ↦ (hV ht.1).1.continuousWithinAt
      open_source := open_preimage_inter hu hv (fun _ ht ↦ (hU ht).1)
      open_target := open_preimage_inter hv hu (fun _ ht ↦ (hV ht).1) }
  exact ⟨ψ, ⟨hxu, show f x ∈ V from hx.symm ▸ hyv⟩, rfl, rfl⟩

end Topology

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem chart_linear_equiv (c : OpenPartialHomeomorph P E) (h₀ : 0 ∈ c.source)
    (hf : ContDiffOn ℝ ∞ c c.source) (hg : ContDiffOn ℝ ∞ c.symm c.target) :
    Nonempty (P ≃L[ℝ] E) := by
  have ht := c.map_source h₀
  have hc := (hf.contDiffAt (c.open_source.mem_nhds h₀)).differentiableAt (by simp)
  have hs := (hg.contDiffAt (c.open_target.mem_nhds ht)).differentiableAt (by simp)
  have hi : DifferentiableAt ℝ c (c.symm (c 0)) := by rwa [c.left_inv h₀]
  have hl : c.symm ∘ c =ᶠ[𝓝 0] id := c.eventually_left_inverse h₀
  have hr : c ∘ c.symm =ᶠ[𝓝 (c 0)] id := c.symm.eventually_left_inverse ht
  have hab := fderiv_comp 0 hs hc
  have hba := fderiv_comp (c 0) hi hs
  rw [hl.fderiv_eq, fderiv_id] at hab
  rw [hr.fderiv_eq, fderiv_id, c.left_inv h₀] at hba
  exact ⟨ContinuousLinearEquiv.equivOfInverse' (fderiv ℝ c 0) (fderiv ℝ c.symm (c 0))
    hba.symm hab.symm⟩

namespace NeutralSlice

variable {G : Type*} [TopologicalSpace G] {e : G ≃ₜ P} {S : G → E → E}
    {x : E} {V : Submodule ℝ E} (s : NeutralSlice e S x V)

/-- The transverse coordinate is a smooth submersion in the manifold
sense. Its expression in the slice chart is the first projection. -/
theorem isSubmersionAt : IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ s.transverse x := by
  obtain ⟨A⟩ := chart_linear_equiv s.chart s.source s.forward s.backward
  let c := s.chart.symm.trans A.toHomeomorph.toOpenPartialHomeomorph
  let d := OpenPartialHomeomorph.refl V
  refine IsSubmersionAt.mk_of_charts A.symm c d ⟨s.target, trivial⟩ (mem_univ _) ?_ ?_
    (fun _ _ ↦ mem_univ _) ?_
  · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    constructor
    · exact contMDiffOn_iff_contDiffOn.mpr
        (A.contDiff.comp_contDiffOn (s.backward.mono fun _ hy ↦ hy.1))
    · exact contMDiffOn_iff_contDiffOn.mpr
        (s.forward.comp A.symm.contDiff.contDiffOn fun _ hy ↦ hy.2)
  · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    exact ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn⟩
  · intro y hy
    rw [c.extend_target'] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    change (s.chart.symm (s.chart (A.symm z))).1 = (A.symm z).1
    exact congrArg Prod.fst (s.chart.left_inv hz.2)

variable {B : Type*} [TopologicalSpace B]

/-- Write the quotient coordinate using a continuous local section of
the model quotient. The inverse chart is obtained by taking the quotient
of the affine slice. No smooth structure on the quotient is assumed. -/
theorem quotient_chart_of_fibers [Group G] (he : e.symm 0 = 1) (h₁ : S 1 =ᶠ[𝓝 x] id)
    (Q : E → B) (hQ : ∀ᶠ y in 𝓝 x, ContinuousAt Q y)
    (σ : B → E) (hσ : ∀ᶠ b in 𝓝 (Q x), ContinuousAt σ b) (hσx : σ (Q x) = x)
    (hsec : ∀ᶠ b in 𝓝 (Q x), Q (σ b) = b)
    (hfib : ∀ᶠ p : E × E in 𝓝 (x, x),
      s.transverse p.1 = s.transverse p.2 ↔ Q p.1 = Q p.2) :
    ∃ ψ : OpenPartialHomeomorph B V, Q x ∈ ψ.source ∧ ψ (Q x) = 0 ∧
      (ψ ∘ Q =ᶠ[𝓝 x] s.transverse) ∧ (∀ v : V, ψ.symm v = Q (x + (v : E))) ∧
      IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (ψ ∘ Q) x := by
  let F := s.transverse ∘ σ
  let J := fun v : V ↦ x + (v : E)
  let H := Q ∘ J
  have hJ : Continuous J := continuous_const.add V.subtypeL.continuous
  have hJ0 : J 0 = x := by simp [J]
  have hF0 : F (Q x) = 0 := by rw [show F (Q x) = s.transverse (σ (Q x)) from rfl, hσx,
    s.transverse_center]
  have hs : Tendsto σ (𝓝 (Q x)) (𝓝 x) := by simpa only [hσx] using hσ.self_of_nhds.tendsto
  have hq : Tendsto s.transverse (𝓝 x) (𝓝 0) := by
    simpa only [s.transverse_center] using s.continuousAt_transverse.tendsto
  have ht : Tendsto J (𝓝 0) (𝓝 x) := by simpa only [hJ0] using hJ.tendsto 0
  have hF : ∀ᶠ b in 𝓝 (Q x), ContinuousAt F b := by
    filter_upwards [hσ, hs.eventually (s.chart.open_target.mem_nhds s.target)] with b hb hb'
    exact (s.smooth_transverse.continuousOn.continuousAt
      (s.chart.open_target.mem_nhds hb')).comp hb
  have hH : ∀ᶠ v in 𝓝 0, ContinuousAt H v := by
    filter_upwards [ht.eventually hQ] with v hv using hv.comp hJ.continuousAt
  have hQx := hQ.self_of_nhds.tendsto
  have hFQ : F ∘ Q =ᶠ[𝓝 x] s.transverse := by
    have hdiag := (hs.comp hQx).prodMk_nhds tendsto_id
    filter_upwards [hdiag.eventually hfib, hQx.eventually hsec] with y hy hy'
    exact hy.mpr hy'
  have hHQ : H ∘ s.transverse =ᶠ[𝓝 x] Q := by
    have hdiag := (ht.comp hq).prodMk_nhds tendsto_id
    filter_upwards [hdiag.eventually hfib, hq.eventually (s.section_germ he h₁)] with y hy hy'
    exact hy.mp hy'
  have hl : ∀ᶠ b in 𝓝 (Q x), H (F b) = b := by
    filter_upwards [hs.eventually hHQ, hsec] with b hb hb' using hb.trans hb'
  have hr : ∀ᶠ v in 𝓝 0, F (H v) = v := by
    filter_upwards [ht.eventually hFQ, s.section_germ he h₁] with v hv hv' using hv.trans hv'
  obtain ⟨ψ, hψ, hψF, hψH⟩ := chart_of_inverse_germs hF0 hF hH hl hr
  have heq : ψ ∘ Q =ᶠ[𝓝 x] s.transverse := by rwa [hψF]
  exact ⟨ψ, hψ, (congrFun hψF _).trans hF0, heq, congrFun hψH,
    s.isSubmersionAt.congr_of_eventuallyEq heq.symm⟩

/-- Continuous local sections of the model quotient and the short-orbit
description of its fibers give the transverse quotient chart of §3.6. -/
theorem quotient_chart [Group G] [IsTopologicalGroup G] (he : e.symm 0 = 1)
    (h₁ : S 1 =ᶠ[𝓝 x] id)
    (hmul : ∀ᶠ p : G × P × E in 𝓝 (1, 0, x),
      S p.1 (S (e.symm p.2.1) p.2.2) = S (p.1 * e.symm p.2.1) p.2.2)
    (Q : E → B) (hQ : ∀ᶠ y in 𝓝 x, ContinuousAt Q y)
    (σ : B → E) (hσ : ∀ᶠ b in 𝓝 (Q x), ContinuousAt σ b) (hσx : σ (Q x) = x)
    (hsec : ∀ᶠ b in 𝓝 (Q x), Q (σ b) = b)
    (hinv : ∀ᶠ p : G × E in 𝓝 (1, x), Q (S p.1 p.2) = Q p.2)
    (hlift : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ p : E × E in 𝓝 (x, x),
      Q p.1 = Q p.2 → ∃ g ∈ U, S g p.1 = p.2) :
    ∃ ψ : OpenPartialHomeomorph B V, Q x ∈ ψ.source ∧ ψ (Q x) = 0 ∧
      (ψ ∘ Q =ᶠ[𝓝 x] s.transverse) ∧ (∀ v : V, ψ.symm v = Q (x + (v : E))) ∧
      IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (ψ ∘ Q) x := by
  refine s.quotient_chart_of_fibers he h₁ Q hQ σ hσ hσx hsec ?_
  rw [nhds_prod_eq] at hinv
  obtain ⟨U, hU, Y, hY, hact⟩ := Filter.mem_prod_iff.mp hinv
  obtain ⟨W, hW, hw, hf⟩ := s.short_orbits he hmul hU
  have ht : Tendsto (Prod.fst : E × E → E) (𝓝 (x, x)) (𝓝 x) := continuous_fst.tendsto _
  filter_upwards [hf, hlift W hW, ht.eventually hY] with p hp hp' hy
  refine hp.trans ⟨?_, hp'⟩
  rintro ⟨g, hg, heq⟩
  have h : Q (S g p.1) = Q p.1 := hact (show (g, p.1) ∈ U ×ˢ Y from ⟨hw hg, hy⟩)
  exact h.symm.trans (congrArg Q heq)

end NeutralSlice

section Transitions

variable {B : Type*} [TopologicalSpace B]
    {E E' W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Submodule ℝ E} {x : E} {Q : E → B} {Q' : E' → B}
    {ψ : OpenPartialHomeomorph B V} {χ : OpenPartialHomeomorph B W}

/-- A smooth comparison of the two reference plaques over the quotient
makes the chart transition smooth. The comparison need only be local
and may depend on the chosen point of the overlap. -/
theorem smooth_slice_transition (hψ : ∀ v : V, ψ.symm v = Q (x + (v : E)))
    (h : ∀ v ∈ ψ.target ∩ ψ.symm ⁻¹' χ.source, ∃ L : E → E',
      ContDiffAt ℝ ∞ L (x + (v : E)) ∧ (Q =ᶠ[𝓝 (x + (v : E))] Q' ∘ L) ∧
      IsSubmersionAt 𝓘(ℝ, E') 𝓘(ℝ, W) ∞ (χ ∘ Q') (L (x + (v : E)))) :
    ContDiffOn ℝ ∞ (χ ∘ ψ.symm) (ψ.target ∩ ψ.symm ⁻¹' χ.source) := by
  intro v hv
  obtain ⟨L, hL, hq, hχ⟩ := h v hv
  have hs := contMDiffAt_iff_contDiffAt.mp hχ.contMDiffAt
  have hj : ContDiffAt ℝ ∞ (fun w : V ↦ x + (w : E)) v :=
    contDiffAt_const.add V.subtypeL.contDiff.contDiffAt
  have hl := hs.comp (x + (v : E)) hL
  refine ((hl.comp (f := fun w : V ↦ x + (w : E)) v hj).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hj.continuousAt.tendsto.eventually hq] with w hw
  exact congrArg χ ((hψ w).trans hw)

end Transitions

end SmoothDynamics.RankOne
