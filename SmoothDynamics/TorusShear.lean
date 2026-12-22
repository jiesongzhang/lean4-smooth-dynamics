/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Conservative shears on products and finite tori

Fubini and invariance of the translated coordinate suffice. There are no
continuity or differentiability hypotheses on the shearing function.
-/

@[expose] public section

open MeasureTheory

namespace SmoothDynamics.TorusShear

noncomputable section

abbrev UnitCircle := AddCircle (1 : ℝ)

/-- Translation in the first variable by a measurable function of the
second preserves a product of a right-invariant measure and any s-finite
measure. -/
theorem prod_shear {G Y : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    [Add G] [MeasurableAdd₂ G] (μ : Measure G) (ν : Measure Y)
    [μ.IsAddRightInvariant] [SFinite μ] [SFinite ν] {a : Y → G} (ha : Measurable a) :
    MeasurePreserving (fun p : G × Y => (p.1 + a p.2, p.2)) (μ.prod ν) (μ.prod ν) := by
  have hm : Measurable (fun p : G × Y => (p.1 + a p.2, p.2)) :=
    (measurable_fst.add (ha.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, ?_⟩
  ext E hE
  rw [Measure.map_apply hm hE, Measure.prod_apply_symm (hm hE), Measure.prod_apply_symm hE]
  apply lintegral_congr
  intro y
  exact (measurePreserving_add_right μ (a y)).measure_preimage
    ((measurable_id.prodMk (measurable_const (a := y))) hE).nullMeasurableSet

section
variable {n : ℕ} {i j : Fin (n + 1)} {g : UnitCircle → UnitCircle}

/-- Add a function of coordinate j to a distinct coordinate i. -/
def shear (i j : Fin (n + 1)) (h : j ≠ i) (g : UnitCircle → UnitCircle) :
    (Fin (n + 1) → UnitCircle) ≃ (Fin (n + 1) → UnitCircle) where
  toFun p k := if k = i then p i + g (p j) else p k
  invFun p k := if k = i then p i - g (p j) else p k
  left_inv p := by
    funext k
    by_cases hk : k = i <;> simp [hk,h]
  right_inv p := by
    funext k
    by_cases hk : k = i <;> simp [hk,h]

theorem continuous_shear (h : j ≠ i) (hg : Continuous g) :
    Continuous (shear i j h g) := by
  apply continuous_pi
  intro k
  change Continuous fun p : Fin (n + 1) → UnitCircle => if k = i then p i + g (p j) else p k
  by_cases hk : k = i
  · simp only [hk, ite_true]
    exact (continuous_apply i).add (hg.comp (continuous_apply j))
  · simp only [hk, ite_false]
    exact continuous_apply k

theorem continuous_shear_symm (h : j ≠ i) (hg : Continuous g) :
    Continuous (shear i j h g).symm := by
  apply continuous_pi
  intro k
  change Continuous fun p : Fin (n + 1) → UnitCircle => if k = i then p i - g (p j) else p k
  by_cases hk : k = i
  · simp only [hk, ite_true]
    exact (continuous_apply i).sub (hg.comp (continuous_apply j))
  · simp only [hk, ite_false]
    exact continuous_apply k

/-- Split off the translated coordinate, use the product lemma, and put
the coordinate back. This works in every finite dimension. -/
theorem shear_preserving (h : j ≠ i) (hg : Measurable g) :
    MeasurePreserving (shear i j h g) volume volume := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => UnitCircle) i
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => UnitCircle) i
  let a := fun p : Fin n → UnitCircle => g (p k)
  let S := fun p : UnitCircle × (Fin n → UnitCircle) => (p.1 + a p.2, p.2)
  have hS : MeasurePreserving S volume volume :=
    prod_shear volume volume (a := a) (hg.comp (measurable_pi_apply k))
  have heq : ⇑(shear i j h g) = ⇑e.symm ∘ S ∘ ⇑e := by
    funext p
    apply e.injective
    rw [Function.comp_apply, e.apply_symm_apply]
    apply Prod.ext
    · change (if i = i then p i + g (p j) else p i) = p i + g (p (i.succAbove k))
      rw [hk, ite_eq_left rfl]
    · funext l
      change (if i.succAbove l = i then p i + g (p j) else p (i.succAbove l)) =
        p (i.succAbove l)
      rw [ite_eq_right (i.succAbove_ne l)]
  rw [heq]
  exact (he.symm e).comp (hS.comp he)

end

end
end SmoothDynamics.TorusShear
