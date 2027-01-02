/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NeutralBox
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The smooth maximal quotient from neutral boxes

The input data here are formulated entirely on the total space, the
model group and the topological quotient. No candidate atlas or section
of the quotient is given. The plaque comparison estimates are only
required for short reference parameters. The proof shrinks each chart
to the neighborhood where these estimates apply.
-/

@[expose] public section

open Filter Function Manifold MeasureTheory MeasureTheory.Measure Metric Module Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {G C M E H Y A : Type*} [Group G] [Group C] [TopologicalSpace C]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace Y] [TopologicalSpace A]
    {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P]
    [NormedSpace ℝ P] {R : RightTranslations G M} {N : Subgroup G} {j : C →* G}
    {x : M} {q : M → Y} {I : ModelWithCorners ℝ E H}

/-- A frame around a translated point. Its curves either stay in fibers
or are described by uniform comparisons back to the reference plaque.
The comparison centers tend to the given reference coordinate. -/
def NeutralFrameAt (I : ModelWithCorners ℝ E H) (R : RightTranslations G M) (q : M → Y)
    (x : M) (c : D → G) (z : M) (w : D) : Prop :=
  ∃ U ∈ 𝓝 (extChartAt I z z), ∃ (d : ℕ) (F : SpanningCurves U d) (g : E → Fin d → ℝ → D),
    UniformlySmooth (fun b : U × Fin d ↦ g b.1 b.2) ∧
    (∀ i, Tendsto (fun b ↦ g b i 0) (𝓝 (extChartAt I z z)) (𝓝 w)) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ b ∈ U, ∀ i : Fin d,
      (∀ t ∈ ball (0 : ℝ) r, q ((extChartAt I z).symm (F.arc b i t)) =
        q ((extChartAt I z).symm b)) ∨
      (∃ y, q y = q x ∧ ∀ t ∈ ball (0 : ℝ) r,
        (extChartAt I z).symm (F.arc b i t) = R.act (c (g b i t)) y)

/-- In the forward direction pointwise smoothness suffices to carry a
slice to a chosen lift. The reverse direction uses bounds along the
neutral testing curves. -/
def PlaqueComparisons (I : ModelWithCorners ℝ E H) (R : RightTranslations G M) (q : M → Y)
    (x : M) (c : D → G) (w₀ : D) : Prop :=
  ∀ᶠ w in 𝓝 w₀, ∀ y, q y = q x →
    ContMDiffAt 𝓘(ℝ, D) I ∞ (fun u ↦ R.act (c u) y) w ∧
    NeutralFrameAt I R q x c (R.act (c w) y) w

namespace NeutralBox

variable (B : NeutralBox R N j x A D)

/-- Comparisons in the reference chart of a given product box. -/
def Comparisons (I : ModelWithCorners ℝ E H) (q : M → Y) : Prop :=
  PlaqueComparisons I R q x B.parameter (B.coord 1)

variable [I.Boundaryless] [FiniteDimensional ℝ D]

/-- Shrink a reference chart and verify the two preimage conditions. -/
theorem chart_of_comparisons (h : R.PreservesFibers q) (hq : Continuous q)
    (hc : B.Comparisons I q) {n : ℕ} (a : TransverseChart D Y n)
    (hx : q x ∈ a.chart.source) (hz : a.chart (q x) = 0) (ha : a.center = B.coord 1)
    (hp : ∀ w, a.projection w = q (R.act (B.parameter w) x))
    (hs : ∀ v ∈ a.chart.target, IsSubmersionAt 𝓘(ℝ, D) 𝓘(ℝ, a.slice) ∞
      (a.chart ∘ a.projection) (a.center + (v : D))) :
    ∃ b : TransverseChart D Y n,
      q x ∈ b.chart.source ∧ b.Lifts I q ∧ b.Spanning I q := by
  obtain ⟨W, hW, hw, hw₀⟩ := _root_.mem_nhds_iff.mp hc
  let u (z : Y) := a.center + (a.chart z : D)
  let U := a.chart.source ∩ u ⁻¹' W
  have hu : ContinuousOn u a.chart.source :=
    continuousOn_const.add (a.slice.subtypeL.continuous.comp_continuousOn a.chart.continuousOn)
  have hU : IsOpen U := hu.isOpen_inter_preimage a.chart.open_source hw
  let b := a.restrict U hU
  have hmem : u (q x) ∈ W := by simpa only [u, hz, Submodule.coe_zero, add_zero, ha] using hw₀
  refine ⟨b, ⟨hx, hx, hmem⟩, ?_, ?_⟩
  · refine TransverseChart.lifts_of_translations h (a := b) hp ?_
    intro y hy v hv
    let v' : a.slice := v
    have hv' : v' ∈ a.chart.target := hv.1
    have hb : u (a.chart.symm v') ∈ W := hv.2.2
    simp only [u, a.chart.right_inv hv'] at hb
    exact (hW hb y hy).1
  · intro z hzb
    have hv := a.chart.map_source hzb.1
    have he : q z = q (R.act (B.parameter (u (q z))) x) :=
      ((a.chart.left_inv hzb.1).symm.trans (a.inverse _ hv)).trans (hp _)
    obtain ⟨y, hy, hyz⟩ := h.over_translate.mp he
    have hf := (hW hzb.2.2 y hy).2
    rw [hyz] at hf
    obtain ⟨V, hv', d, F, g, hg, hg₀, r, hr, hg'⟩ := hf
    exact TransverseChart.test_of_translations (a := a) h hq hzb.1 hp (hs _ hv)
      hv' F hg hg₀ hr hg'

end NeutralBox

/-- A fixed Euclidean space of dimension equal to the plaque dimension
minus the dimension of the neutral orbits. -/
abbrev TransverseModel (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  Fin (finrank ℝ D - finrank ℝ P) → ℝ


/-- Geometric data for a neutral reference plaque above every point.
The neutral inclusion and the coordinate on the intersection with the
kernel are common to all boxes. -/
def HasNeutralBoxes (I : ModelWithCorners ℝ E H) (R : RightTranslations G M)
    (N : Subgroup G) (q : M → Y) (C A : Type*) [Group C] [TopologicalSpace C]
    [TopologicalSpace G] [TopologicalSpace A] (D P : Type) [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] : Prop :=
  ∃ (j : C →* G) (e : N.comap j ≃ₜ P), Continuous j ∧ e.symm 0 = 1 ∧
    ContDiff ℝ ∞ (fun p : P × P ↦ e (e.symm p.1 * (e.symm p.2)⁻¹)) ∧
    (∀ (v : P) (t s : ℝ), e.symm ((t + s) • v) = e.symm (t • v) * e.symm (s • v)) ∧
    ∀ x, ∃ B : NeutralBox R N j x A D, B.Comparisons I q

variable [I.Boundaryless] [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]
    [T1Space Y] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [N.Normal] [T2Space C] [IsTopologicalGroup C]

/-- Construct a cover by reference charts and verify the spanning and lift
conditions. The right Haar measure is chosen in the proof. -/
theorem HasNeutralBoxes.cover (hbox : HasNeutralBoxes I R N q C A D P)
    (hq : IsQuotientMap q) (hN : IsClosed (N : Set G))
    (hc : ∀ g, Continuous (R.act g)) (hx : ∀ x, Continuous (fun g ↦ R.act g x))
    (hd : ∀ x, {g | R.act g x = x}.Countable)
    (hf : ∀ a b, q a = q b ↔ ∃ n ∈ N, R.act n a = b) :
    ∃ a : Y → TransverseChart D Y (finrank ℝ D - finrank ℝ P),
      (∀ y, y ∈ (a y).chart.source) ∧ (∀ y, (a y).Lifts I q) ∧ (∀ y, (a y).Spanning I q) := by
  obtain ⟨j, e, hj, he, hdiv, hline, hb⟩ := hbox
  let : MeasurableSpace (N.comap j) := borel _
  have : BorelSpace (N.comap j) := ⟨rfl⟩
  have : SecondCountableTopology (N.comap j) :=
    e.isInducing.secondCountableTopology
  have : LocallyCompactSpace (N.comap j) := e.isOpenEmbedding.locallyCompactSpace
  let μ := (Measure.haar (G := N.comap j)).inv
  have h (y : Y) : ∃ b : TransverseChart D Y (finrank ℝ D - finrank ℝ P),
      y ∈ b.chart.source ∧ b.Lifts I q ∧ b.Spanning I q := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    obtain ⟨B, hB⟩ := hb x
    obtain ⟨a, hm, hz, ha, hp, hs⟩ := B.transverse_chart hN hj hq hc (hx x)
      (hd x) hf μ e he hdiv hline
    exact B.chart_of_comparisons (RightTranslations.preservesFibers_of_normal hf)
      hq.continuous hB a hm hz ha hp (fun v hv ↦ (hs v hv).2)
  choose a hm hl hs using h
  exact ⟨a, hm, hl, hs⟩

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- The smooth quotient assertion for a normal subgroup, independently of
whether the projection is a maximal factor of a subaction. -/
theorem HasNeutralBoxes.smooth_quotient (hbox : HasNeutralBoxes I R N q C A D P)
    (hq : IsQuotientMap q) (hN : IsClosed (N : Set G))
    (hc : ∀ g, Continuous (R.act g)) (hx : ∀ x, Continuous (fun g ↦ R.act g x))
    (hd : ∀ x, {g | R.act g x = x}.Countable)
    (hf : ∀ a b, q a = q b ↔ ∃ n ∈ N, R.act n a = b) :
    ∃ _ : ChartedSpace (TransverseModel D P) Y,
      IsManifold 𝓘(ℝ, TransverseModel D P) ∞ Y ∧ IsSubmersion I 𝓘(ℝ, TransverseModel D P) ∞ q := by
  obtain ⟨a, hm, hl, hs⟩ := hbox.cover hq hN hc hx hd hf
  choose c hsrc hpatch using
    fun y ↦ (a y).product_patch hq.continuous (hl y) ((hs y).smooth hq.continuous)
  exact smooth_quotient_atlas hq.continuous hq.surjective c (fun y ↦ (hsrc y).symm ▸ hm y) hpatch

variable {Γ : Type*} [CommGroup Γ] {α : Γ →* Equiv.Perm M} {K : Subgroup Γ}

/-- Smooth maximal quotient criterion from neutral boxes, without a
prescribed atlas on `Y`. This combines the local slice, the comparison
estimates, the spanning regularity theorem and the submersion theorem. -/
theorem IsMaximalFactor.smooth_base_of_neutral_boxes (Hq : IsMaximalFactor α K q)
    (ha : ∀ t, ContMDiff I I ∞ (α t)) (hN : IsClosed (N : Set G))
    (hc : ∀ g, Continuous (R.act g)) (hx : ∀ x, Continuous (fun g ↦ R.act g x))
    (hd : ∀ x, {g | R.act g x = x}.Countable)
    (hf : ∀ a b, q a = q b ↔ ∃ n ∈ N, R.act n a = b)
    (hbox : HasNeutralBoxes I R N q C A D P) :
    ∃ _ : ChartedSpace (TransverseModel D P) Y,
      IsManifold 𝓘(ℝ, TransverseModel D P) ∞ Y ∧ IsSubmersion I 𝓘(ℝ, TransverseModel D P) ∞ q ∧
      ∃! b : (Γ ⧸ K) →* (Y ≃ₜ Y), (∀ t : Γ, ∀ x, b t (q x) = q (α t x)) ∧
        ∀ t : Γ ⧸ K, ContMDiff 𝓘(ℝ, TransverseModel D P) 𝓘(ℝ, TransverseModel D P) ∞ (b t) := by
  obtain ⟨a, hm, hl, hs⟩ := hbox.cover Hq.quotient hN hc hx hd hf
  exact Hq.smooth_base_of_spanning ha a hm hl hs

end SmoothDynamics.RankOne
