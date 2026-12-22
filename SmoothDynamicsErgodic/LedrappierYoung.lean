/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamicsErgodic.RectangleRate

/-!
# A two-rate Ledrappier–Young formula for finite observations

Two purely geometric inclusions convert probabilities of mixed cylinders into
local dimensions. The limits concern the conditional laws of the fast and
full plaques. Their exponents use the entropy of the next symbol conditioned
on the respective plaque. Generation is only needed to identify the full
entropy with the Kolmogorov–Sinai entropy of the system.

Reference for the smooth formula: F. Ledrappier and L.-S. Young, The metric
entropy of diffeomorphisms, Part II, Theorem C' (1985). This file treats a
finite observation with a slow factor and compatible metric scales.
-/

@[expose] public section

open MeasureTheory Filter Set Metric
open SmoothDynamics SmoothDynamics.Subordinate SmoothDynamics.ConditionalPlaques
open SmoothDynamics.TwoSpeed SmoothDynamics.ConditionalCylinder SmoothDynamics.GrowthTransport
open SmoothDynamics.LocalDimension SmoothDynamics.EntropyDimension
open scoped Topology

namespace SmoothDynamicsErgodic

variable {X Y I J : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [MeasurableEq Y] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Only inclusions relative to the atom matter to its conditional law. -/
theorem dimension_of_fits {a : X → Y} {D : X → ℕ → Set X} {χ h : ℝ} (ha : Measurable a)
    (hχ : 0 < χ) (hf : ∀ᵐ x ∂μ, Fits a x (D x) χ)
    (hr : ∀ᵐ x ∂μ, HasRate (fun n => (law μ a x).real (D x n)) (-h)) :
    ∀ᵐ x ∂μ, HasLocalDimension (law μ a x) x (h / χ) := by
  filter_upwards [hf, hr, ae_same_label (μ := μ) ha] with x hx hm he
  obtain ⟨r, s, hr, hs, hi⟩ := hx
  apply exponent_of_bounds (fun _ _ h => measureReal_mono (ball_subset_ball h))
    hχ hr hs hm hm
  · filter_upwards [hi] with n hn
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [he] with y hy using fun hd => hn.2.2 ⟨hd, hy⟩
  · filter_upwards [hi] with n hn
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [he] with y hy using fun hd => hn.2.1 ⟨hd, hy⟩

variable [MeasurableSpace I] [StandardBorelSpace I] [Fintype I]
  [MeasurableSpace J] [StandardBorelSpace J]
  {T : X ≃ X} {p : X → I} {b : I → J} {k : ℕ → ℕ} {χ₁ χ₂ : ℝ}

/-- **Two-rate Ledrappier–Young formula.** No conditional dimension, mass
comparison, or asymptotic independence hypothesis is required. The time ratio
matches the two spatial scales. The statement also works at equal rates. -/
theorem two_rate (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) (h₁ : 0 < χ₁) (h₂ : 0 < χ₂)
    (hk : ∀ n, k n ≤ n) (hθ : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (χ₂ / χ₁)))
    (hf : ∀ᵐ x ∂μ, Fits (fast T p b) x (atom T (fast T p b) x) χ₁)
    (hs : ∀ᵐ x ∂μ, Fits (past T p) x (fun n => rect T p b x (k n) n) χ₂) :
    let h₁ := cost μ (fastAlg T p b) (hp.comp ht.measurable)
    let h₂ := cost μ (pastAlg T p) (hp.comp ht.measurable)
    ∀ᵐ x ∂μ, HasLocalDimension (law μ (fast T p b) x) x (h₁ / χ₁) ∧
      HasLocalDimension (law μ (past T p) x) x (h₁ / χ₁ + (h₂ - h₁) / χ₂) := by
  have hm := measurable_fast ht.measurable hi hp hb
  have hr := rate_of_symbol ht hm (hp.comp ht.measurable) (fast_step T p b hb)
  have hu := dimension_of_fits hm h₁ hf hr
  have hv := dimension_of_fits (measurable_past hi hp) h₂ hs
    (rectangle_rate ht hi hp hb hk hθ)
  have he (a d : ℝ) : (d - (1 - χ₂ / χ₁) * a) / χ₂ = a / χ₁ + (d - a) / χ₂ := by
    field_simp
    ring
  rw [he] at hv
  exact hu.and hv

end SmoothDynamicsErgodic
