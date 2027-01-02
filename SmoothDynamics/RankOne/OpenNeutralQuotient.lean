/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.OpenSlice
public import SmoothDynamics.RankOne.TransverseChart

/-!
# A reference chart without a prior quotient section

For an open model projection the transverse slice itself supplies the
inverse chart. The fiber test on the reference plaque and the local
neutral action suffice. Only a continuous family of translations on the
ambient quotient is needed for the openness argument.
-/

@[expose] public section

open Filter Function Manifold MeasureTheory MeasureTheory.Measure Module Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {Y : Type*} [TopologicalSpace Y]

/-- The topological chart and its affine inverse follow from local
openness and the identification of the fibers with short orbits. -/
theorem NeutralSlice.chart_of_open {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {e : G ≃ₜ P} {S : G → D → D} {p : D} {V : Submodule ℝ D}
    (s : NeutralSlice e S p V) (he : e.symm 0 = 1) (h₁ : S 1 =ᶠ[𝓝 p] id)
    (hmul : ∀ᶠ b : G × P × D in 𝓝 (1, 0, p),
      S b.1 (S (e.symm b.2.1) b.2.2) = S (b.1 * e.symm b.2.1) b.2.2)
    (Q : D → Y) (ho : ∀ᶠ w in 𝓝 p, map Q (𝓝 w) = 𝓝 (Q w))
    (hinv : ∀ᶠ b : G × D in 𝓝 (1, p), Q (S b.1 b.2) = Q b.2)
    (hlift : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ b : D × D in 𝓝 (p, p),
      Q b.1 = Q b.2 → ∃ g ∈ U, S g b.1 = b.2) :
    ∃ ψ : OpenPartialHomeomorph Y V, Q p ∈ ψ.source ∧ ψ (Q p) = 0 ∧
      (ψ ∘ Q =ᶠ[𝓝 p] s.transverse) ∧ (∀ v : V, ψ.symm v = Q (p + (v : D))) := by
  have hf : ∀ᶠ b : D × D in 𝓝 (p, p), s.transverse b.1 = s.transverse b.2 ↔
      Q b.1 = Q b.2 := by
    rw [nhds_prod_eq] at hinv
    obtain ⟨U, hU, A, hA, hm⟩ := Filter.mem_prod_iff.mp hinv
    obtain ⟨W, hW, hw, hs⟩ := s.short_orbits he hmul hU
    have ht : Tendsto (Prod.fst : D × D → D) (𝓝 (p, p)) (𝓝 p) := continuous_fst.tendsto _
    filter_upwards [hs, hlift W hW, ht.eventually hA] with b hb hb' ha
    refine hb.trans ⟨?_, hb'⟩
    rintro ⟨g, hg, h⟩
    have hq : Q (S g b.1) = Q b.1 := hm (show (g, b.1) ∈ U ×ˢ A from ⟨hw hg, ha⟩)
    exact hq.symm.trans (congrArg Q h)
  let J := fun v : V ↦ p + (v : D)
  have hJ : Continuous J := continuous_const.add V.subtypeL.continuous
  have hj : J 0 = p := by simp [J]
  have ht : ∀ᶠ w in 𝓝 p, ContinuousAt s.transverse w := by
    filter_upwards [s.chart.open_target.mem_nhds s.target] with w hw
    exact s.smooth_transverse.continuousOn.continuousAt (s.chart.open_target.mem_nhds hw)
  obtain ⟨a, ha, heq, hq⟩ := chart_of_open_projection ho ht hJ s.transverse_center hj
    (s.section_germ he h₁) hf
  have ha0 : a 0 = Q p := (congrFun heq 0).trans (congrArg Q hj)
  refine ⟨a.symm, ha0 ▸ a.map_source ha, ?_, hq, congrFun heq⟩
  rw [← ha0, a.left_inv ha]

variable {C : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C]
    {H : Subgroup C} [MeasurableSpace H] [OpensMeasurableSpace H] [MeasurableMul H]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ D]

/-- The reference chart with a fixed base dimension and the submersion
property around every point of the affine section. Local openness replaces
the continuous section input of `neutral_quotient_chart`. -/
theorem transverse_chart_of_open (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] (e : H ≃ₜ P) (he : e.symm 0 = 1)
    (hdiv : ContDiff ℝ ∞ (fun p : P × P ↦ e (e.symm p.1 * (e.symm p.2)⁻¹)))
    (hline : ∀ (v : P) (t s : ℝ), e.symm ((t + s) • v) = e.symm (t • v) * e.symm (s • v))
    (h : OpenPartialHomeomorph C D) (h₀ : (1 : C) ∈ h.source)
    (S : H → D → D) (hs : SmoothSlices S)
    (hact : ∀ᶠ p : H × D in 𝓝 (1, h 1), S p.1 p.2 = h ((p.1 : C) * h.symm p.2))
    (Q : C → Y) (ho : ∀ᶠ c in 𝓝 (1 : C), map Q (𝓝 c) = 𝓝 (Q c))
    (hfib : ∀ᶠ p : C × C in 𝓝 (1, 1), Q p.1 = Q p.2 ↔ p.2 / p.1 ∈ H) :
    ∃ a : TransverseChart D Y (finrank ℝ D - finrank ℝ P),
      Q 1 ∈ a.chart.source ∧ a.chart (Q 1) = 0 ∧ a.center = h 1 ∧
      a.projection = Q ∘ h.symm ∧
      ∀ v ∈ a.chart.target, a.center + (v : D) ∈ h.target ∧
        IsSubmersionAt 𝓘(ℝ, D) 𝓘(ℝ, a.slice) ∞ (a.chart ∘ a.projection)
          (a.center + (v : D)) := by
  obtain ⟨h₁, hmul, hfree⟩ := subgroup_action_germs h₀ hact e he
  obtain ⟨V, ⟨s⟩⟩ := exists_neutral_slice μ e he hdiv hline S hs (h 1) h₁ hmul hfree
  obtain ⟨hinv, hlift⟩ := subgroup_coset_germs h₀ hact Q hfib
  have ht : Tendsto h.symm (𝓝 (h 1)) (𝓝 1) := by
    simpa only [h.left_inv h₀] using (h.symm.continuousAt (h.map_source h₀)).tendsto
  let R := Q ∘ h.symm
  have hr : ∀ᶠ w in 𝓝 (h 1), map R (𝓝 w) = 𝓝 (R w) := by
    filter_upwards [ht.eventually ho, h.open_target.mem_nhds (h.map_source h₀)] with w hw hw'
    rw [show R = Q ∘ h.symm from rfl, ← Filter.map_map, h.symm.map_nhds_eq hw', hw, comp_apply]
  obtain ⟨ψ, hψ, hz, heq, hback⟩ := s.chart_of_open he h₁ hmul R hr hinv hlift
  have h0 : R (h 1) = Q 1 := congrArg Q (h.left_inv h₀)
  rw [h0] at hψ hz
  let U := h.target ∩ {w | IsSubmersionAt 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ (ψ ∘ R) w}
  have hu : IsOpen U := h.open_target.inter isOpen_isSubmersionAt
  let J := fun v : V ↦ h 1 + (v : D)
  have hJ : Continuous J := continuous_const.add V.subtypeL.continuous
  let χ := (ψ.symm.restrOpen (J ⁻¹' U) (hu.preimage hJ)).symm
  refine ⟨s.transverseChart χ R hback, ⟨hψ, ?_⟩, hz, rfl, rfl, fun _ hv ↦ hv.2⟩
  change h 1 + (ψ (Q 1) : D) ∈ U
  rw [hz, Submodule.coe_zero, add_zero]
  exact ⟨h.map_source h₀, s.isSubmersionAt.congr_of_eventuallyEq heq.symm⟩

end SmoothDynamics.RankOne
