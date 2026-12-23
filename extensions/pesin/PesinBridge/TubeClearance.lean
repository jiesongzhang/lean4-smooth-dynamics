module

public import PesinBridge.TubeDistance
public import SmoothDynamics.BoundaryClearance
import Mathlib.Tactic.Linarith

/-!
# Choosing a cut stable on backward tubes

A tube of radius δ contracts by a factor exp(-tn) after shifting the
backward orbit by n. A summable boundary layer estimate for the distance
to a compact block gives an orbit-dependent δ that prevents crossing the
chosen cut at any backward time.
-/

@[expose] public section

open MeasureTheory Set SmoothDynamics.BoundaryClearance

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] {f : X ≃ X} {t R δ : ℝ} {x y : X}

/-- Dropping the first n backward iterates shrinks the radius by the
corresponding exponential factor. -/
theorem tube_tail (hy : y ∈ Tube f t δ x) (n : ℕ) :
    f.symm^[n] y ∈ Tube f t (δ * Real.exp (-t * n)) (f.symm^[n] x) := by
  intro i
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, mul_assoc,
    ← Real.exp_add, ← mul_add, add_comm (n : ℝ), ← Nat.cast_add]
  exact hy (i + n)

private theorem cut_stable {u v r : ℝ} (h : |u - v| < |u - r|) : v < r ↔ u < r := by
  rcases lt_or_ge u r with hu | hu
  · rw [abs_of_neg (sub_neg.mpr hu)] at h
    exact iff_of_true (by linarith [(abs_lt.mp h).1]) hu
  · rw [abs_of_nonneg (sub_nonneg.mpr hu)] at h
    exact iff_of_false (by linarith [(abs_lt.mp h).2]) hu.not_gt

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : Set X}

/-- A single cut in the prescribed interval works along almost every
backward orbit. The inner radius can depend on the center, but works
simultaneously for all points of its tube and all times. -/
theorem exists_tube_clearance (hi : MeasurePreserving f.symm μ μ) (hc : Continuous f.symm)
    (hA : IsCompact A) (ht : 0 < t) (hR : 0 < R) :
    ∃ r ∈ Ioo R (2 * R), ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Tube f t δ x, ∀ n : ℕ,
      (tubeDist f t R A (f.symm^[n] y) < r ↔ tubeDist f t R A (f.symm^[n] x) < r) ∧
        f.symm^[n] y ∈ Tube f t R (f.symm^[n] x) := by
  let w (n : ℕ) := Real.exp (-t * n)
  have hw (n : ℕ) : 0 < w n := Real.exp_pos _
  have hsum : Summable w := Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos ht)
    (fun _ => le_rfl)
  have hvol : volume (Ioo R (2 * R)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨r, hr, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae (ae_summable_layers μ (measurable_tubeDist hc hA t R) hsum))
  refine ⟨r, hr, ?_⟩
  filter_upwards [ae_clearance_of_summable (b := fun z => |tubeDist f t R A z - r|)
    hi hw hgood] with x hx
  obtain ⟨D, hD, hbound⟩ := hx
  obtain ⟨δ, hδ, hsmall⟩ := exists_between (lt_min hD hR)
  obtain ⟨hδD, hδR⟩ := lt_min_iff.mp hsmall
  refine ⟨δ, hδ, fun y hy n => ?_⟩
  have htail := tube_tail hy n
  refine ⟨cut_stable ((abs_tubeDist_sub_le (mul_pos hδ (hw n)).le htail).trans_lt
    ((mul_lt_mul_of_pos_right hδD (hw n)).trans_le (hbound n))), ?_⟩
  have hw' : w n ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Nat.cast_nonneg n))
  exact tube_mono ((mul_le_of_le_one_right hδ.le hw').trans hδR.le) htail

end InvariantGraphs
