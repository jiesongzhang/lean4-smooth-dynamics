/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SliceQuotient

/-!
# The local quotient of a neutral plaque

In the notation of §3.6, the model plaque is part of the group `C` and
`H` is the subgroup acting by changes of origin. Only a homeomorphism
`h` between the model and the smooth plaque coordinates is required.
A smooth spatial family agreeing locally with the transported translations
then gives a smooth submersion to the new quotient coordinates.
-/

@[expose] public section

open Filter Function MeasureTheory MeasureTheory.Measure Set Manifold
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {C : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    {H : Subgroup C} {B : Type*}

section Transport

variable {P E : Type*} [TopologicalSpace P] [Zero P] [TopologicalSpace E]
    {h : OpenPartialHomeomorph C E} {S : H → E → E}

omit [IsTopologicalGroup C] in
private theorem tendsto_model_origin (h₀ : (1 : C) ∈ h.source) :
    Tendsto h.symm (𝓝 (h 1)) (𝓝 1) := by
  simpa only [h.left_inv h₀] using (h.symm.continuousAt (h.map_source h₀)).tendsto

private theorem tendsto_origin_mul {α : Type*} {l : Filter α} {g : α → H} {y : α → E}
    (h₀ : (1 : C) ∈ h.source) (hg : Tendsto g l (𝓝 1)) (hy : Tendsto y l (𝓝 (h 1))) :
    Tendsto (fun a ↦ (g a : C) * h.symm (y a)) l (𝓝 1) := by
  have ht : Tendsto (fun a ↦ (g a : C)) l (𝓝 1) :=
    (continuous_subtype_val.tendsto (1 : H)).comp hg
  simpa only [one_mul, comp_apply] using ht.mul ((tendsto_model_origin h₀).comp hy)

/-- Transported left translations have the local group law and an
isolated stabilizer at the plaque center. -/
theorem subgroup_action_germs (h₀ : (1 : C) ∈ h.source)
    (hact : ∀ᶠ p : H × E in 𝓝 (1, h 1), S p.1 p.2 = h ((p.1 : C) * h.symm p.2))
    (e : H ≃ₜ P) (he : e.symm 0 = 1) :
    (S 1 =ᶠ[𝓝 (h 1)] id) ∧
    (∀ᶠ p : H × P × E in 𝓝 (1, 0, h 1),
      S p.1 (S (e.symm p.2.1) p.2.2) = S (p.1 * e.symm p.2.1) p.2.2) ∧
    (∀ᶠ u in 𝓝 (0 : P), S (e.symm u) (h 1) = h 1 → u = 0) := by
  have hu : Tendsto e.symm (𝓝 0) (𝓝 1) := by simpa only [he] using e.symm.continuous.tendsto 0
  refine ⟨?_, ?_, ?_⟩
  · have ht : Tendsto (fun y : E ↦ ((1 : H), y)) (𝓝 (h 1)) (𝓝 (1, h 1)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hact, h.open_target.mem_nhds (h.map_source h₀)] with y hy hy'
    exact hy.trans (by simp only [Subgroup.coe_one, one_mul, h.right_inv hy', id_eq])
  · let l := 𝓝 ((1 : H), (0 : P), h 1)
    have hg : Tendsto (fun p : H × P × E ↦ p.1) l (𝓝 1) := continuous_fst.tendsto _
    have hv : Tendsto (fun p : H × P × E ↦ e.symm p.2.1) l (𝓝 1) :=
      hu.comp ((continuous_fst.comp continuous_snd).tendsto _)
    have hy : Tendsto (fun p : H × P × E ↦ p.2.2) l (𝓝 (h 1)) :=
      (continuous_snd.comp continuous_snd).tendsto _
    have hgv : Tendsto (fun p : H × P × E ↦ p.1 * e.symm p.2.1) l (𝓝 1) := by
      simpa only [one_mul] using hg.mul hv
    have hm := tendsto_origin_mul h₀ hv hy
    have h₁ := (hv.prodMk_nhds hy).eventually hact
    have ht : Tendsto (fun p : H × P × E ↦ S (e.symm p.2.1) p.2.2) l (𝓝 (h 1)) :=
      ((h.continuousAt h₀).tendsto.comp hm).congr' (EventuallyEq.symm h₁)
    filter_upwards [h₁, (hg.prodMk_nhds ht).eventually hact,
      (hgv.prodMk_nhds hy).eventually hact, hm.eventually (h.open_source.mem_nhds h₀)]
      with p hp hq hr hs
    rw [hq, hp, h.left_inv hs, hr, Subgroup.coe_mul, mul_assoc]
  · have ht : Tendsto (fun u ↦ (e.symm u : C)) (𝓝 0) (𝓝 1) :=
      (continuous_subtype_val.tendsto (1 : H)).comp hu
    filter_upwards [(hu.prodMk_nhds (tendsto_const_nhds (x := h 1))).eventually hact,
      ht.eventually (h.open_source.mem_nhds h₀)] with u hu' hv
    intro hfix
    have heq : h (e.symm u : C) = h 1 := by
      simpa only [h.left_inv h₀, mul_one] using hu'.symm.trans hfix
    exact e.symm.injective ((Subtype.ext (h.injOn hv h₀ heq)).trans he.symm)

/-- Nearby points in one coset differ by an arbitrarily small element
of the subgroup. Conversely, these short translations fix the quotient. -/
theorem subgroup_coset_germs (h₀ : (1 : C) ∈ h.source)
    (hact : ∀ᶠ p : H × E in 𝓝 (1, h 1), S p.1 p.2 = h ((p.1 : C) * h.symm p.2))
    (Q : C → B) (hfib : ∀ᶠ p : C × C in 𝓝 (1, 1), Q p.1 = Q p.2 ↔ p.2 / p.1 ∈ H) :
    (∀ᶠ p : H × E in 𝓝 (1, h 1), (Q ∘ h.symm) (S p.1 p.2) = (Q ∘ h.symm) p.2) ∧
    (∀ U ∈ 𝓝 (1 : H), ∀ᶠ p : E × E in 𝓝 (h 1, h 1),
      (Q ∘ h.symm) p.1 = (Q ∘ h.symm) p.2 → ∃ g ∈ U, S g p.1 = p.2) := by
  have hx := tendsto_model_origin h₀
  constructor
  · have hg : Tendsto (Prod.fst : H × E → H) (𝓝 (1, h 1)) (𝓝 1) := continuous_fst.tendsto _
    have hy : Tendsto (Prod.snd : H × E → E) (𝓝 (1, h 1)) (𝓝 (h 1)) := continuous_snd.tendsto _
    have ht := tendsto_origin_mul h₀ hg hy
    filter_upwards [hact, ht.eventually (h.open_source.mem_nhds h₀),
      ((hx.comp hy).prodMk_nhds ht).eventually hfib] with p hp hs hq
    rw [comp_apply, hp, h.left_inv hs]
    exact (hq.mpr (by rw [comp_apply, mul_div_cancel_right]; exact p.1.property)).symm
  · intro U hU
    rw [nhds_prod_eq] at hact
    obtain ⟨W, hW, Y, hY, hWY⟩ := Filter.mem_prod_iff.mp hact
    obtain ⟨D, hD, hDW⟩ := (mem_nhds_subtype (H : Set C) 1 (U ∩ W)).mp (inter_mem hU hW)
    have ht : Tendsto (Prod.fst : E × E → E) (𝓝 (h 1, h 1)) (𝓝 (h 1)) :=
      continuous_fst.tendsto _
    have hu : Tendsto (Prod.snd : E × E → E) (𝓝 (h 1, h 1)) (𝓝 (h 1)) :=
      continuous_snd.tendsto _
    have hd : Tendsto (fun p : E × E ↦ h.symm p.2 / h.symm p.1) (𝓝 (h 1, h 1)) (𝓝 1) := by
      simpa only [div_self', comp_apply] using (hx.comp hu).div' (hx.comp ht)
    filter_upwards [((hx.comp ht).prodMk_nhds (hx.comp hu)).eventually hfib, hd.eventually hD,
      ht.eventually hY, hu.eventually (h.open_target.mem_nhds (h.map_source h₀))]
      with p hp hd' hy ht'
    intro heq
    let g : H := ⟨h.symm p.2 / h.symm p.1, hp.mp heq⟩
    have hg : g ∈ U ∩ W := hDW hd'
    have hmove : S g p.1 = h ((g : C) * h.symm p.1) :=
      hWY (show (g, p.1) ∈ W ×ˢ Y from ⟨hg.2, hy⟩)
    refine ⟨g, hg.1, hmove.trans ?_⟩
    exact (congrArg h (div_mul_cancel (h.symm p.2) (h.symm p.1))).trans (h.right_inv ht')

end Transport

variable [TopologicalSpace B] [T2Space C] [MeasurableSpace H] [OpensMeasurableSpace H]
    [MeasurableMul H] {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

/-- The local quotient chart of §3.6. The map to the model quotient
has a local section and locally its fibers are cosets of `H`. The chart
is chosen so that the quotient map in plaque coordinates is a smooth
submersion near every point of the affine slice over its target. -/
theorem neutral_quotient_chart (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] (e : H ≃ₜ P) (he : e.symm 0 = 1)
    (hdiv : ContDiff ℝ ∞ (fun p : P × P ↦ e (e.symm p.1 * (e.symm p.2)⁻¹)))
    (hline : ∀ (v : P) (t s : ℝ), e.symm ((t + s) • v) = e.symm (t • v) * e.symm (s • v))
    (h : OpenPartialHomeomorph C E) (h₀ : (1 : C) ∈ h.source)
    (S : H → E → E) (hs : SmoothSlices S)
    (hact : ∀ᶠ p : H × E in 𝓝 (1, h 1), S p.1 p.2 = h ((p.1 : C) * h.symm p.2))
    (Q : C → B) (hQ : ∀ᶠ c in 𝓝 (1 : C), ContinuousAt Q c)
    (hfib : ∀ᶠ p : C × C in 𝓝 (1, 1), Q p.1 = Q p.2 ↔ p.2 / p.1 ∈ H)
    (σ : B → C) (hσ : ∀ᶠ b in 𝓝 (Q 1), ContinuousAt σ b) (hx : σ (Q 1) = 1)
    (hsec : ∀ᶠ b in 𝓝 (Q 1), Q (σ b) = b) :
    ∃ (V : Submodule ℝ E) (s : NeutralSlice e S (h 1) V) (ψ : OpenPartialHomeomorph B V),
      Q 1 ∈ ψ.source ∧ ψ (Q 1) = 0 ∧ (ψ ∘ Q ∘ h.symm =ᶠ[𝓝 (h 1)] s.transverse) ∧
      (∀ v : V, ψ.symm v = Q (h.symm (h 1 + (v : E)))) ∧
      (∀ v ∈ ψ.target, h 1 + (v : E) ∈ h.target ∧
        IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (ψ ∘ Q ∘ h.symm) (h 1 + (v : E))) := by
  obtain ⟨h₁, hmul, hfree⟩ := subgroup_action_germs h₀ hact e he
  obtain ⟨V, ⟨s⟩⟩ := exists_neutral_slice μ e he hdiv hline S hs (h 1) h₁ hmul hfree
  obtain ⟨hinv, hlift⟩ := subgroup_coset_germs h₀ hact Q hfib
  let R := Q ∘ h.symm
  let τ := h ∘ σ
  have hR₀ : R (h 1) = Q 1 := congrArg Q (h.left_inv h₀)
  have hR : ∀ᶠ y in 𝓝 (h 1), ContinuousAt R y := by
    filter_upwards [(tendsto_model_origin h₀).eventually hQ,
      h.open_target.mem_nhds (h.map_source h₀)] with y hy ht
    exact hy.comp (h.symm.continuousAt ht)
  have ht : Tendsto σ (𝓝 (Q 1)) (𝓝 1) := by simpa only [hx] using hσ.self_of_nhds.tendsto
  have hσ' := ht.eventually (h.open_source.mem_nhds h₀)
  have hτ : ∀ᶠ b in 𝓝 (R (h 1)), ContinuousAt τ b := by
    rw [hR₀]
    filter_upwards [hσ', hσ] with b hb hb' using (h.continuousAt hb).comp hb'
  have hτ₀ : τ (R (h 1)) = h 1 := by rw [hR₀, show τ (Q 1) = h (σ (Q 1)) from rfl, hx]
  have hτsec : ∀ᶠ b in 𝓝 (R (h 1)), R (τ b) = b := by
    rw [hR₀]
    filter_upwards [hσ', hsec] with b hb hb' using (congrArg Q (h.left_inv hb)).trans hb'
  obtain ⟨ψ, hψ, hz, heq, hback, hsub⟩ :=
    s.quotient_chart he h₁ hmul R hR τ hτ hτ₀ hτsec hinv hlift
  rw [hR₀] at hψ hz
  let U := h.target ∩ {y | IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (ψ ∘ R) y}
  have hu : IsOpen U := h.open_target.inter isOpen_isSubmersionAt
  let J := fun v : V ↦ h 1 + (v : E)
  have hJ : Continuous J := continuous_const.add V.subtypeL.continuous
  let χ := (ψ.symm.restrOpen (J ⁻¹' U) (hu.preimage hJ)).symm
  refine ⟨V, s, χ, ⟨hψ, ?_⟩, hz, heq, hback, fun _ hv ↦ hv.2⟩
  change h 1 + (ψ (Q 1) : E) ∈ U
  rw [hz, Submodule.coe_zero, add_zero]
  exact ⟨h.map_source h₀, hsub⟩

end SmoothDynamics.RankOne
