/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Conditional mass of relative neighborhoods

A measurable label `a` models a partition. Conditioning on the label gives a probability
on the observed fiber for almost every center. In a second countable space the center is
also in its support. These facts let us pass from a geometric statement about a plaque
to positivity of its conditional mass, without selecting a measurable radius.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Metric Set
open scoped Topology

namespace SmoothDynamics.ConditionalPlaques

variable {X Y : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- The conditional sample agrees with the original point on every observation
measurable for the conditioning σ-algebra, one fixed observation at a time. -/
theorem ae_same_observation [MeasurableSpace Y] [MeasurableEq Y]
    (hm : m ≤ mX) {a : X → Y} (ha : Measurable[m] a) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, a y = a x := by
  apply ae_of_ae_trim hm
  apply Measure.ae_ae_of_ae_compProd (κ := condExpKernel μ m)
    (p := fun z ↦ a z.2 = a z.1)
  rw [compProd_trim_condExpKernel hm]
  have hd : @Measurable X (X × X) mX (m.prod mX) Function.diag :=
    (measurable_id'' hm).prod measurable_id
  have hs : @MeasurableSet (X × X) (m.prod mX) {z | a z.2 = a z.1} :=
    measurableSet_eq_fun ((ha.mono hm le_rfl).comp measurable_snd) (ha.comp measurable_fst)
  exact (@ae_map_iff X (X × X) mX (m.prod mX) μ Function.diag
    (@Measurable.aemeasurable X (X × X) mX (m.prod mX) Function.diag μ hd)
    (fun z ↦ a z.2 = a z.1) hs).mpr (ae_of_all _ fun _ ↦ rfl)

/-- For a fixed measurable set, almost every point of the set assigns it positive
conditional probability. There is no requirement that the set be saturated. -/
theorem ae_pos_on_set (hm : m ≤ mX) {U : Set X} (hU : MeasurableSet U) :
    ∀ᵐ x ∂μ, x ∈ U → 0 < condExpKernel μ m x U := by
  let κ := condExpKernel μ m
  let P : X × X → Prop := fun z ↦ z.2 ∈ U → 0 < κ z.1 U
  have hP : @MeasurableSet (X × X) (m.prod mX) {z | P z} := by
    have ht : @MeasurableSet (X × X) (m.prod mX) {z | 0 < κ z.1 U} :=
      measurableSet_lt measurable_const ((κ.measurable_coe hU).comp measurable_fst)
    have hu : @MeasurableSet (X × X) (m.prod mX) {z | z.2 ∈ U} := measurable_snd hU
    rw [show {z | P z} = {z : X × X | z.2 ∈ U}ᶜ ∪ {z | 0 < κ z.1 U} by
      ext z
      simp only [P, mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]]
    exact hu.compl.union ht
  have hj : ∀ᵐ z ∂(μ.trim hm ⊗ₘ κ), P z := by
    apply Measure.ae_compProd_of_ae_ae hP
    refine ae_of_all _ fun x ↦ ?_
    by_cases h : κ x U = 0
    · have h' : ∀ᵐ y ∂κ x, y ∉ U := by simpa only [ae_iff, not_not, ofPred_mem_eq] using h
      filter_upwards [h'] with y hy using fun hmem ↦ (hy hmem).elim
    · exact ae_of_all _ fun _ _ ↦ bot_lt_iff_ne_bot.mpr h
  have hd : @Measurable X (X × X) mX (m.prod mX) Function.diag :=
    (measurable_id'' hm).prod measurable_id
  rw [show κ = condExpKernel μ m from rfl, compProd_trim_condExpKernel hm] at hj
  exact @ae_of_ae_map X (X × X) mX (m.prod mX) μ Function.diag
    (@Measurable.aemeasurable X (X × X) mX (m.prod mX) Function.diag μ hd) P hj

/-- The support property holds simultaneously for all neighborhoods at almost
every point. A countable basis avoids an uncountable intersection of full sets. -/
theorem ae_mem_support [TopologicalSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (hm : m ≤ mX) :
    ∀ᵐ x ∂μ, x ∈ (condExpKernel μ m x).support := by
  have h : ∀ᵐ x ∂μ, ∀ U ∈ countableBasis X, x ∈ U → 0 < condExpKernel μ m x U :=
    (ae_ball_iff (countable_countableBasis X)).mpr fun _ hU ↦
      ae_pos_on_set hm ((isBasis_countableBasis X).isOpen hU).measurableSet
  filter_upwards [h] with x hx
  rw [Measure.mem_support_iff_forall]
  intro V hV
  obtain ⟨U, hU, hxU, hUV⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp hV
  exact (hx U hU hxU).trans_le (measure_mono hUV)

variable [mY : MeasurableSpace Y] [MeasurableEq Y] {a : X → Y}

/-- The conditional kernel for a measurable partition labelled by `a`. -/
noncomputable abbrev law (μ : Measure X) [IsFiniteMeasure μ] (a : X → Y) (x : X) :
    Measure X := condExpKernel μ (mY.comap a) x

theorem ae_same_label (ha : Measurable a) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ a x, a y = a x :=
  ae_same_observation ha.comap_le (measurable_iff_comap_le.mpr le_rfl)

/-- A relative neighborhood of the center in its own atom has positive conditional
mass. The plaque family `U` and the radii do not have to be jointly measurable. -/
theorem ae_pos_of_relative_nhds [TopologicalSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (ha : Measurable a) {U : X → Set X}
    (h : ∀ᵐ x ∂μ, U x ∈ 𝓝[{y | a y = a x}] x) :
    ∀ᵐ x ∂μ, 0 < (law μ a x).real (U x) := by
  filter_upwards [h, ae_same_label (μ := μ) ha, ae_mem_support (μ := μ) ha.comap_le]
    with x hx hf hs
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hx
  have hpos : 0 < law μ a x V := (Measure.mem_support_iff_forall x).mp hs _ hV
  have hle : V ≤ᵐ[law μ a x] U x := by
    filter_upwards [hf] with y hy using fun hv ↦ hsub ⟨hv, hy⟩
  exact ENNReal.toReal_pos (hpos.trans_le (measure_mono_ae hle)).ne' (measure_ne_top _ _)

section Projection

variable {Z W : Type*} [MetricSpace X] [TopologicalSpace Z] {π : X → Z}
    {b : Z → W} {P : X → Set Z}

omit mX [StandardBorelSpace X] mY [MeasurableEq Y] in
/-- Geometric form of local subordination. Near the center, the projected
atom enters a plaque in which the target label is locally constant. Global
inclusion of the projected atom in a single embedded plaque is unnecessary. -/
theorem projected_relative_nhds {x : X}
    (hπ : ContinuousWithinAt π {y | a y = a x} x)
    (hP : ∀ᶠ y in 𝓝[{y | a y = a x}] x, π y ∈ P x)
    (hb : {w | b w = b (π x)} ∈ 𝓝[P x] (π x)) :
    {y | b (π y) = b (π x)} ∈ 𝓝[{y | a y = a x}] x :=
  (tendsto_nhdsWithin_iff.mpr ⟨hπ, hP⟩) hb

/-- A geometric hypothesis on atoms implies a conditional almost-sure
statement inside a sufficiently small ball. -/
theorem ae_projected_label (ha : Measurable a) (hπ : Continuous π)
    (hP : ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝[{y | a y = a x}] x, π y ∈ P x)
    (hb : ∀ᵐ x ∂μ, {w | b w = b (π x)} ∈ 𝓝[P x] (π x)) :
    ∀ᵐ x ∂μ, ∃ r > (0 : ℝ), ∀ᵐ y ∂law μ a x,
      y ∈ ball x r → b (π y) = b (π x) := by
  filter_upwards [ae_same_label (μ := μ) ha, hP, hb] with x hf hp he
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (projected_relative_nhds hπ.continuousWithinAt hp he)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hf] with y hy using fun hball ↦ hsub ⟨hball, hy⟩

/-- The projected label has positive conditional probability. The target label
need not be countable and the two partitions need not refine one another. -/
theorem ae_projected_mass_pos [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ha : Measurable a) (hπ : Continuous π)
    (hP : ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝[{y | a y = a x}] x, π y ∈ P x)
    (hb : ∀ᵐ x ∂μ, {w | b w = b (π x)} ∈ 𝓝[P x] (π x)) :
    ∀ᵐ x ∂μ, 0 < (law μ a x).real {y | b (π y) = b (π x)} := by
  apply ae_pos_of_relative_nhds ha
  filter_upwards [hP, hb] with x hp he
  exact projected_relative_nhds hπ.continuousWithinAt hp he

end Projection
end SmoothDynamics.ConditionalPlaques
