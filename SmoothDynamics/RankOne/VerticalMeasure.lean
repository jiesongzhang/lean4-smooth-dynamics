/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Deformation
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# Volume preservation for the deformation

A finite Borel measure invariant under the translations is also invariant
under continuous translations depending only on the orbit. We approximate
the translation parameter by simple functions. Each level set of a simple
approximant is invariant, so the formula follows there by ordinary
translation invariance. Open sets and the inverse translation then give
equality for Borel sets. This argument requires no disintegration theorem
and no closedness of the orbits.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace SmoothDynamics.RankOne

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [AddAction V X]
    {μ : Measure X} (hm : ∀ v : V, MeasurePreserving (fun x : X => v +ᵥ x) μ μ)

include hm

private theorem simple_preimage (u : SimpleFunc X V)
    (hu : ∀ (v : V) x, u (v +ᵥ x) = u x) {s : Set X} (hs : MeasurableSet s) :
    μ ((fun x => u x +ᵥ x) ⁻¹' s) = μ s := by
  have partition (B : Set X) : μ B = ∑ v ∈ u.range, μ (u ⁻¹' {v} ∩ B) := by
    have h := u.sum_range_measure_preimage_singleton (μ.restrict B)
    simp only [Measure.restrict_apply (u.measurableSet_fiber _), Measure.restrict_apply_univ] at h
    exact h.symm
  rw [partition _, partition s]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← (hm v).measure_preimage ((u.measurableSet_fiber v).inter hs).nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hu]
  exact and_congr_right fun h => by rw [h]

variable [TopologicalSpace X] [BorelSpace X] [ContinuousVAdd V X]
    [SecondCountableTopology V]

private theorem open_preimage_le {u : X → V} (hc : Continuous u)
    (hu : ∀ (v : V) x, u (v +ᵥ x) = u x) {s : Set X} (hs : IsOpen s) :
    μ ((fun x => u x +ᵥ x) ⁻¹' s) ≤ μ s := by
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let f := SimpleFunc.approxOn u hc.measurable univ 0 (mem_univ _)
  have hf (n : ℕ) (v : V) (x : X) : f n (v +ᵥ x) = f n x := by
    simp only [f, SimpleFunc.approxOn, SimpleFunc.coe_comp, comp_apply, hu]
  let U : ℕ → Set X := fun n => {x | ∀ m ≥ n, f m x +ᵥ x ∈ s}
  have hU : Monotone U := fun _ _ hij _ hx m hm => hx m (hij.trans hm)
  have hsub : ((fun x => u x +ᵥ x) ⁻¹' s) ⊆ ⋃ n, U n := by
    intro x hx
    have ht : Tendsto (fun n => f n x) atTop (𝓝 (u x)) :=
      SimpleFunc.tendsto_approxOn hc.measurable (mem_univ _) (subset_closure (mem_univ _))
    exact mem_iUnion.mpr (eventually_atTop.mp
      ((ht.vadd_const x).eventually (hs.eventually_mem hx)))
  refine (measure_mono hsub).trans ?_
  rw [hU.measure_iUnion]
  refine iSup_le fun n => ?_
  exact (measure_mono (show U n ⊆ (fun x => f n x +ᵥ x) ⁻¹' s from
    fun _ hx => hx n le_rfl)).trans_eq (simple_preimage hm _ (hf n) hs.measurableSet)

/-- Translation by a continuous parameter constant along the orbits
preserves every finite invariant Borel measure. -/
theorem measurePreserving_invariant_vadd [IsFiniteMeasure μ] {u : X → V}
    (hc : Continuous u) (hu : ∀ (v : V) x, u (v +ᵥ x) = u x) :
    MeasurePreserving (fun x => u x +ᵥ x) μ μ := by
  let f : X → X := fun x => u x +ᵥ x
  have hf : Continuous f := hc.vadd continuous_id
  have hopen (s : Set X) (hs : IsOpen s) : μ.map f s = μ s := by
    rw [Measure.map_apply hf.measurable hs.measurableSet]
    refine le_antisymm (open_preimage_le hm hc hu hs) ?_
    have hi := open_preimage_le hm hc.neg (fun v x => congrArg Neg.neg (hu v x))
      (hs.preimage hf)
    simpa only [preimage_preimage, comp_def, f, hu, Pi.neg_apply, vadd_vadd, add_neg_cancel,
      zero_vadd, preimage_id'] using hi
  exact ⟨hf.measurable, ext_of_generate_finite _ BorelSpace.measurable_eq isPiSystem_isOpen
    hopen (hopen _ isOpen_univ)⟩

namespace VerticalData

variable {Γ Y : Type*} [Group Γ] [NormedSpace ℝ V] (D : VerticalData Γ X Y V)
    [TopologicalSpace Y] {η : Y → V} [IsFiniteMeasure μ]

theorem measurePreserving_shift (hq : Continuous D.q) (hη : Continuous η) (t : ℝ) :
    MeasurePreserving (D.shift η t) μ μ :=
  measurePreserving_invariant_vadd hm (continuous_const.smul (hη.comp hq))
    (fun _ _ => by simp only [D.vertical])

/-- The conjugated group action preserves the original measure. -/
theorem measurePreserving_perturbed (hq : Continuous D.q) (hη : Continuous η)
    (hρ : ∀ g, MeasurePreserving (D.ρ g) μ μ) (t : ℝ) (g : Γ) :
    MeasurePreserving (D.perturbed η t g) μ μ :=
  (D.measurePreserving_shift hm hq hη t).comp
    ((hρ g).comp (D.measurePreserving_shift hm hq hη (-t)))

end VerticalData

end SmoothDynamics.RankOne
