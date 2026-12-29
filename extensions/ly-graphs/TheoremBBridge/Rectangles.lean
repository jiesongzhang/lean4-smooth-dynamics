import TheoremBBridge.BlockProduct
import TheoremBBridge.WordRate
import SmoothDynamicsErgodic.ExactDimension

/-!
# Exact dimensionality from two-sided words

Each half of the rectangle may discard information from the full word.
The two halves need only fit ambient balls jointly, on a conull set.
Restricting to a past atom makes the backward word constant, so the
forward half then fits balls for the corresponding conditional measure.
The reverse statement holds on future atoms. These are the only metric
inclusions in the proof.
-/

open MeasureTheory Filter Metric Set
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamics.EntropyDimension
open LedrappierYoung
open scoped Topology

namespace InvariantGraphs.TwoSided

variable {X : Type} [MetricSpace X] {S : Set X} {χ d : ℝ}

/-- Both radius sequences have the same exponential rate. They may
fluctuate and depend on the centre. No measurability of the radii is used. -/
def FitsAt (S : Set X) (x : X) (C : ℕ → Set X) (χ : ℝ) : Prop :=
  ∃ r s : ℕ → ℝ, HasRate r (-χ) ∧ HasRate s (-χ) ∧
    ∀ᶠ n in atTop, ball x (r n) ∩ S ⊆ C n ∧ C n ∩ S ⊆ ball x (s n)

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {x : X} {C : ℕ → Set X}

/-- A local dimension gives the mass rate of any fitting sequence. -/
theorem FitsAt.rate (h : FitsAt S x C χ) (hχ : 0 < χ)
    (hS : ∀ᵐ y ∂μ, y ∈ S) (hd : HasLocalDimension μ x d) :
    HasRate (fun n => μ.real (C n)) (d * -χ) := by
  obtain ⟨r, s, hr, hs, hinc⟩ := h
  have hlo := HasExponent.hasRate hd hχ hr
  have hhi := HasExponent.hasRate hd hχ hs
  have hl : ∀ᶠ n in atTop, μ.real (ball x (r n)) ≤ μ.real (C n) := by
    filter_upwards [hinc] with n hn
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hS] with y hy using fun hb => hn.1 ⟨hb, hy⟩
  have hh : ∀ᶠ n in atTop, μ.real (C n) ≤ μ.real (ball x (s n)) := by
    filter_upwards [hinc] with n hn
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hS] with y hy using fun hc => hn.2 ⟨hc, hy⟩
  have hp := (hlo.1.and hl).mono fun _ hn => hn.1.trans_le hn.2
  refine ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo.2 hhi.2 ?_ ?_⟩
  · filter_upwards [hlo.1, hl] with n hn he
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn he) (by positivity)
  · filter_upwards [hp, hh] with n hn he
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn he) (by positivity)

/-- Conversely a mass rate for a fitting sequence determines the
local dimension through all radii. -/
theorem FitsAt.dimension (h : FitsAt S x C χ) (hχ : 0 < χ)
    (hS : ∀ᵐ y ∂μ, y ∈ S) (hm : HasRate (fun n => μ.real (C n)) (d * -χ)) :
    HasLocalDimension μ x d := by
  obtain ⟨r, s, hr, hs, hinc⟩ := h
  rw [mul_neg] at hm
  suffices HasLocalDimension μ x (d * χ / χ) by rwa [mul_div_cancel_right₀ _ hχ.ne'] at this
  refine exponent_of_bounds (u := fun t => μ.real (ball x t))
    (fun _ _ hle => measureReal_mono (ball_subset_ball hle)) hχ hr hs hm hm ?_ ?_
  · filter_upwards [hinc] with n hn
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hS] with y hy using fun hc => hn.2 ⟨hc, hy⟩
  · filter_upwards [hinc] with n hn
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hS] with y hy using fun hb => hn.1 ⟨hb, hy⟩

section Conditional

variable [StandardBorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {U V : ℕ → Block X} {a : Label X}

/-- The opposite half of the rectangle is fixed under conditioning.
Hence the mass rate for this half follows from conditional dimension. -/
theorem half_rate (hχ : 0 < χ) (hS : ∀ᵐ y ∂ν, y ∈ S)
    (hfit : ∀ᵐ x ∂ν, FitsAt S x (fun n => (U n).cell x ∩ (V n).cell x) χ)
    (hv : ∀ n, (V n).space.comap (V n).read ≤ a.alg)
    (hd : ∀ᵐ x ∂ν, HasLocalDimension (a.law ν x) x d) :
    ∀ᵐ x ∂ν, HasRate (fun n => (U n).mass a.l ν x) (d * -χ) := by
  filter_upwards [hfit, hd, ae_ae_condExpKernel a.le hS, ae_same_label (μ := ν) a.meas]
    with x hf hx hs he
  have hfinite := (a.disintegration ν).finite x
  have hr := hf.rate hχ (μ := a.law ν x) hs hx
  have eq (n : ℕ) : (U n).mass a.l ν x =
      (a.law ν x).real ((U n).cell x ∩ (V n).cell x) := by
    have hm : Measurable[a.alg] (V n).read := measurable_iff_comap_le.mpr (hv n)
    apply measureReal_congr
    filter_upwards [he] with y hy using (and_iff_left (hm.factorsThrough hy)).symm
  simp_rw [eq]
  exact hr

variable {I : Type} [MeasurableSpace I] [Fintype I] [StandardBorelSpace I]
    {T : X ≃ X} {p : X → I} {e : ℝ}

/-- For a common finite observation, each side can be an arbitrary
coarsening of the corresponding finite name. Neither side needs a
single Lyapunov rate. The exponents d and e concern only conditional laws. -/
theorem dimension_sum (ht : Ergodic T ν) (hi : Measurable T.symm) (hp : Measurable p)
    (hU : ∀ n, (U n).Coarser (centeredWord ht.measurable hp n))
    (hV : ∀ n, (V n).Coarser (centeredWord hi hp n))
    (hχ : 0 < χ) (hS : ∀ᵐ y ∂ν, y ∈ S)
    (hfit : ∀ᵐ x ∂ν, FitsAt S x (fun n => (U n).cell x ∩ (V n).cell x) χ)
    (hd : ∀ᵐ x ∂ν, HasLocalDimension (law ν (past T p) x) x d)
    (he : ∀ᵐ x ∂ν, HasLocalDimension (law ν (past T.symm p) x) x e) :
    ∀ᵐ x ∂ν, HasLocalDimension ν x (d + e) := by
  have hinv : Ergodic T.symm ν := Ergodic.symm (e := ⟨T, ht.measurable, hi⟩) ht
  have hu (n : ℕ) : (U n).space.comap (U n).read ≤ pastAlg T.symm p :=
    (hU n).alg.trans (centeredWord_le_future ht.measurable hp n)
  have hv (n : ℕ) : (V n).space.comap (V n).read ≤ pastAlg T p :=
    (hV n).alg.trans (centeredWord_le_future hi hp n)
  have h₁ := half_rate (a := PartitionBridge.pastLabel T hi hp) hχ hS hfit hv hd
  have h₂ := half_rate (a := PartitionBridge.pastLabel T.symm ht.measurable hp) (V := U)
    (U := V) hχ hS (by simpa only [inter_comm] using hfit) hu he
  have hP := centeredWord_rates ht hi hp
  have hQ := centeredWord_rates hinv ht.measurable hp
  have hr := pair_rate (measurable_past hi hp) (measurable_past (T := T.symm) ht.measurable hp)
    hU hV hu (hP.mono fun _ h => h.2) (hP.mono fun _ h => h.1)
    (hQ.mono fun _ h => h.2) (hQ.mono fun _ h => h.1) h₁ h₂
  filter_upwards [hfit, hr] with x hx hrate
  apply hx.dimension hχ hS
  simpa only [Block.pair_cell, add_mul] using hrate

end Conditional
end InvariantGraphs.TwoSided
