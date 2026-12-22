/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.GraphDimension
public import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Positive restrictions of ergodic image measures

For an ergodic source and a Lipschitz target map the lower Hausdorff dimension
of a factor measure can be computed after restricting the source to any
positive measurable set. This allows small-ball bounds to be checked on a
single positive block. The maps need not be invertible.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SmoothDynamics.GraphDimension

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f : X → X} {P : Set X}

/-- Every positive outer measure set contains a positive part that visits
a given measurable set of positive measure at a single finite time. -/
theorem positive_visit (hf : Ergodic f μ) (hP : MeasurableSet P) (hp : 0 < μ P)
    {E : Set X} (hE : 0 < μ E) : ∃ n : ℕ, 0 < μ (E ∩ (f^[n] ⁻¹' P)) := by
  let U := ⋃ n : ℕ, f^[n] ⁻¹' P
  have hu : MeasurableSet U := MeasurableSet.iUnion fun n => hP.preimage (hf.measurable.iterate n)
  have hsub : f ⁻¹' U ⊆ U := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (show f x ∈ U from hx)
    exact mem_iUnion.mpr ⟨n + 1, by simpa only [mem_preimage, Function.iterate_succ_apply] using hn⟩
  have ha : U =ᵐ[μ] univ := by
    refine (hf.ae_empty_or_univ_of_preimage_ae_le hu.nullMeasurableSet
      hsub.eventuallySubset).resolve_left ?_
    intro he
    have hu' := hp.trans_le (measure_mono (show P ⊆ U from fun _ hx => mem_iUnion.mpr ⟨0, hx⟩))
    rw [measure_congr he, measure_empty] at hu'
    exact hu'.false
  have hb : μ E ≤ μ (⋃ n : ℕ, E ∩ (f^[n] ⁻¹' P)) := by
    rw [← inter_iUnion]
    apply measure_mono_ae
    filter_upwards [ha] with x hx
    exact fun he => ⟨he, hx.mpr (mem_univ x)⟩
  exact exists_measure_pos_of_not_measure_iUnion_null (hE.trans_le hb).ne'

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {F : Y → Y} {Φ : X → Y} {K : ℝ≥0}

/-- A positive restriction suffices for lower Hausdorff dimension in a
Lipschitz factor of an ergodic system. The semiconjugacy itself is measurable. -/
theorem lowerHD_map_eq_restrict (hf : Ergodic f μ) (hΦ : Measurable Φ)
    (hsemi : Function.Semiconj Φ f F) (hF : LipschitzWith K F)
    (hP : MeasurableSet P) (hp : 0 < μ P) :
    lowerHD (μ.map Φ) = lowerHD ((μ.restrict P).map Φ) := by
  rw [lowerHD_map_eq_iInf hΦ.aemeasurable, lowerHD_map_eq_iInf hΦ.aemeasurable]
  refine le_antisymm (le_iInf₂ fun E hE => iInf₂_le E
    (hE.trans_le (Measure.restrict_le_self E))) ?_
  refine le_iInf₂ fun E hE => ?_
  obtain ⟨n, hn⟩ := positive_visit hf hP hp hE
  have hn' : 0 < μ.restrict P (f^[n] '' E) := by
    rw [Measure.restrict_apply' hP]
    refine hn.trans_le ((measure_mono ?_).trans
      ((hf.toMeasurePreserving.iterate n).measure_preimage_le _))
    exact fun x hx => ⟨mem_image_of_mem _ hx.1, hx.2⟩
  refine iInf₂_le_of_le (f^[n] '' E) hn'
    ((dimH_mono ?_).trans ((hF.iterate n).dimH_image_le (Φ '' E)))
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨Φ x, mem_image_of_mem _ hx, (hsemi.iterate_right n x).symm⟩

end SmoothDynamics.GraphDimension
