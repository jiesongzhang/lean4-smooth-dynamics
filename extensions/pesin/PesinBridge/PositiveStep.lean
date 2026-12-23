import PesinBridge.SupportGerm
import SmoothDynamics.ConditionalCylinder
import SmoothDynamics.ConditionalTower

/-!
# Positive conditional masses from inner tubes

For a fixed finite iterate, continuity controls the new initial part of
the orbit, while the backward tube estimate controls the remaining tail.
The label can be modified on a null set without affecting the argument.
-/

open Filter MeasureTheory Set
open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalPlaques
open SmoothDynamics.ConditionalTower

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] {f : X ≃ X} {t : ℝ}

/-- The preimage of a positive-radius tube at the image point contains a
positive-radius tube at the original point. No restriction on the rate
is needed. -/
theorem exists_tube_mapsTo (hc : Continuous f) (x : X) (t : ℝ)
    {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ MapsTo f (Tube f t r x) (Tube f t R (f x)) := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) R hR
  obtain ⟨r, hr, hsmall⟩ := exists_between (lt_min hδ (mul_pos hR (Real.exp_pos (-t))))
  refine ⟨r, hr, ?_⟩
  intro y hy n
  rcases n with _ | n
  · have hd : dist x y ≤ r := by simpa using hy 0
    have hdy : dist y x < δ := by rw [dist_comm]; exact hd.trans_lt (lt_min_iff.mp hsmall).1
    simpa [dist_comm] using (hclose hdy).le
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Nat.cast_succ, mul_add, mul_one, add_comm, Real.exp_add, ← mul_assoc]
    exact (hy n).trans (mul_le_mul_of_nonneg_right
      (lt_min_iff.mp hsmall).2.le (Real.exp_pos _).le)

/-- A finite forward iterate sends a sufficiently small tube into any
prescribed tube at the final center. -/
theorem exists_tube_mapsTo_iterate (hc : Continuous f) (x : X) (t : ℝ) (n : ℕ)
    {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ MapsTo f^[n] (Tube f t r x) (Tube f t R (f^[n] x)) := by
  induction n generalizing R with
  | zero => exact ⟨R, hR, fun _ h => h⟩
  | succ n ih =>
    rw [Function.iterate_succ']
    obtain ⟨s, hs, hs'⟩ := exists_tube_mapsTo hc (f^[n] x) t hR
    obtain ⟨r, hr, hr'⟩ := ih hs
    exact ⟨r, hr, hs'.comp hr'⟩

variable [MeasurableSpace X]

/-- Every positive-radius tube at the distinguished center has positive mass. -/
theorem TubeSupport.tube_pos {x : X} {ρ : Measure X}
    (hs : TubeSupport f t x ρ) {R : ℝ} (hR : 0 < R) :
    0 < ρ (Tube f t R x) := by
  obtain ⟨r, hr, hpos⟩ := hs R hR
  have hx : x ∈ Tube f t r x := by
    intro n
    rw [dist_self]
    exact (mul_pos hr (Real.exp_pos _)).le
  exact (hpos x hx 1 one_pos).trans_le (measure_mono inter_subset_right)

variable [StandardBorelSpace X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y}

/-- Positive conditional masses at all finite times. Inner tubes need
only be contained in the label atom on a common conull set. -/
theorem positive_mass_of_tube_on (hf : MeasurePreserving f μ μ) (hc : Continuous f)
    (ha : Measurable a) {Z : Set X} (hZ : ∀ᵐ x ∂μ, x ∈ Z)
    (hinner : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ∩ Z ⊆ {y | a y = a x})
    (hs : ∀ᵐ x ∂μ, TubeSupport f t x (law μ a x)) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < mass μ f a x n := by
  refine ae_all_iff.mpr fun n => ?_
  have hfn := (hf.iterate n).quasiMeasurePreserving
  filter_upwards [hs, hfn.ae hinner, ae_ae_condExpKernel ha.comap_le (hfn.ae hZ)]
    with x hx hinner' hZ'
  obtain ⟨R, hR, hsub⟩ := hinner'
  obtain ⟨r, hr, hmap⟩ := exists_tube_mapsTo_iterate hc x t n hR
  have hin : Tube f t r x ≤ᵐ[law μ a x] atom f a x n := by
    filter_upwards [hZ'] with y hy using fun h => hsub ⟨hmap h, hy⟩
  exact ENNReal.toReal_pos ((hx.tube_pos hr).trans_le (measure_mono_ae hin)).ne'
    (measure_ne_top _ _)

/-- A positive inner radius and tube support give the positivity part of
the one-step information hypothesis. -/
theorem positive_step_of_tube (hf : MeasurePreserving f μ μ) (hc : Continuous f)
    (ha : Measurable a)
    (hinner : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ {y | a y = a x})
    (hs : ∀ᵐ x ∂μ, TubeSupport f t x (law μ a x)) :
    ∀ᵐ x ∂μ, 0 < mass μ f a x 1 := by
  have h := positive_mass_of_tube_on hf hc ha (Z := univ) (ae_of_all _ mem_univ)
    (by simpa using hinner) hs
  exact h.mono fun _ hx => hx 1

end InvariantGraphs
