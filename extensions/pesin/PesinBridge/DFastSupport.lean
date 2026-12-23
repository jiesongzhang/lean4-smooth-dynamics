import PesinBridge.DFastClosed
import PesinBridge.SupportGerm

/-!
# Extending conditional fast membership to the whole support

When the first point is fixed, the tracking constant is fixed too.
The approximating sequence in the second variable may therefore use
any full conditional measure set, with no compact-block constraint.
-/

open MeasureTheory Filter Set Metric
open SmoothDynamics.ConditionalPlaques

namespace InvariantGraphs

variable {X Z : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [MetricSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → ℕ → Bool}
    {f : X ≃ X} {F : Z ≃ Z} {φ : X → Z} {c τ : ℝ}

/-- Almost every first point detects the entire support of its base
conditional measure inside the lifted fast leaf. -/
theorem WindowTracking.support_of_conditional (ht : WindowTracking μ f F τ φ a c)
    (hφ : Function.Semiconj φ f F) (ha : Measurable a) (hc : c < τ)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ a x, φ y ∈ FastLeaf F τ (φ x)) :
    ∀ᵐ x ∂μ, ∀ y ∈ (law μ a x).support, φ y ∈ FastLeaf F τ (φ x) := by
  obtain ⟨G, U, _, hU, htrack⟩ := ht
  filter_upwards [hU, ae_same_label (μ := μ) ha, h] with x hx he hf y hy
  let S := {z | a z = a x ∧ φ z ∈ FastLeaf F τ (φ x)}
  have hS : ∀ᵐ z ∂law μ a x, z ∈ S := he.and hf
  have hcl : y ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_contra hn
    apply ((Measure.mem_support_iff_forall y).mp hy _ (ball_mem_nhds y hε)).ne'
    refine measure_mono_null ?_ (ae_iff.mp hS)
    exact fun z hz hzS => hn ⟨z, hzS, (dist_comm y z).trans_lt (mem_ball.mp hz)⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose k hk hd using fun n => fast_window_exists hφ hc (hu n).2 n
  exact htrack (G x) (fun _ => x) u k x y (tendsto_atTop_mono hk tendsto_id)
    tendsto_const_nhds hlim fun n => ⟨hx, le_rfl, (hu n).1.symm, hd n⟩

omit [BorelSpace X] [CompactSpace X] in
theorem TubeSupport.exists_tube_subset_support {x : X} {ρ : Measure X} {t : ℝ}
    (hs : TubeSupport f t x ρ) : ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ ρ.support := by
  obtain ⟨r, hr, hm⟩ := hs 1 zero_lt_one
  refine ⟨r, hr, fun y hy => (Measure.mem_support_iff_forall y).mpr ?_⟩
  intro V hV
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hV
  exact lt_of_lt_of_le (hm y hy ε hε) (measure_mono (inter_subset_left.trans hb))

/-- A local tube of every typical base point lifts pointwise into the fast
leaf under the conditional almost-everywhere hypothesis. -/
theorem WindowTracking.tube_of_conditional (ht : WindowTracking μ f F τ φ a c)
    (hφ : Function.Semiconj φ f F) (ha : Measurable a) (hc : c < τ)
    {t : ℝ} (hs : ∀ᵐ x ∂μ, TubeSupport f t x (law μ a x))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ a x, φ y ∈ FastLeaf F τ (φ x)) :
    ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Tube f t r x, φ y ∈ FastLeaf F τ (φ x) := by
  filter_upwards [hs, ht.support_of_conditional hφ ha hc h] with x hx hf
  obtain ⟨r, hr, hsub⟩ := hx.exists_tube_subset_support
  exact ⟨r, hr, fun y hy => hf y (hsub hy)⟩

end InvariantGraphs
