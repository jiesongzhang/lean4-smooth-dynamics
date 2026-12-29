import TheoremBBridge.SpectrumCenter
import Mathlib.Dynamics.Ergodic.Conservative
import SmoothDynamics.PartialGrowth

/-!
# Two-sided tests for a tangent exponent

A comparison along recurrent times in each direction suffices at a regular
point. This permits a transfer through a map whose derivative is bounded by
an arbitrary measurable function, with no integrability assumption.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology

namespace LedrappierYoung.Vertical

theorem le_of_returns {u v : ℕ → ℝ} {r s C : ℝ}
    (hu : HasRate u r) (hv : HasRate v s) (hC : 0 < C)
    (h : ∃ᶠ n in atTop, u n ≤ C * v n) : r ≤ s := by
  have ht := ((hasRate_const hC).mul hv).2
  rw [zero_add] at ht
  apply le_of_tendsto_of_tendsto_of_frequently hu.2 ht
  exact (h.and_eventually hu.1).mono fun n hn =>
    mul_le_mul_of_nonneg_left (Real.log_le_log hn.2 hn.1) (by positivity)

theorem recurrent_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {K : X → ℝ} (hK : Measurable K) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, 0 < C ∧ ∃ᶠ n in atTop, K (f^[n] x) ≤ C := by
  have hs (m : ℕ) := hf.conservative.ae_mem_imp_frequently_image_mem
    (s := {x | K x ≤ (m : ℝ)}) (measurableSet_le hK measurable_const).nullMeasurableSet
  filter_upwards [ae_all_iff.mpr hs] with x hx
  obtain ⟨m, hm⟩ := exists_nat_gt (max (K x) 0)
  exact ⟨m, lt_of_le_of_lt (le_max_right _ _) hm, hx m ((le_max_left _ _).trans hm.le)⟩

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

/-- Two-sided upper bounds characterize vectors in a single exponent space. -/
def Extremal (d : ℕ) {N : Type} [MetricSpace N] [ChartedSpace E(d) N]
    [RiemannianBundle TX(d,N)] (F : N ≃ N) (z : N) : Prop :=
  ∀ v : TangentSpace I(d) z, v ≠ 0 → ∃ r s : ℝ,
    HasRate (tangentNorm d F z v) r ∧ HasRate (tangentNorm d F.symm z v) s ∧
    ∀ t : ℝ, r ≤ t → s ≤ -t → HasRate (tangentNorm d F z v) t

theorem ae_extremal {d : ℕ} {N : Type} [MetricSpace N] [MeasurableSpace N]
    [BorelSpace N] [CompactSpace N] [ChartedSpace E(d) N] [IsManifold I(d) 1 N]
    [RiemannianBundle TX(d,N)] [IsContinuousRiemannianBundle E(d) TX(d,N)]
    {F : N ≃ᵐ N} {ν : Measure N} [IsProbabilityMeasure ν] (he : Ergodic F ν)
    (hF : ContMDiff I(d) I(d) 1 F) (hFi : ContMDiff I(d) I(d) 1 F.symm) :
    ∀ᵐ z ∂ν, Extremal d F.toEquiv z := by
  let a := SmoothDynamics.Frame.choose d N
  have hid : Function.Semiconj id F F.toEquiv := fun _ => rfl
  obtain ⟨ha, hma, hia, hia'⟩ := gen_spec a F.toEquiv hF hFi measurable_id ν
  filter_upwards [SmoothDynamics.MatrixFlags.ae_flags he _ ha hma hia hia'] with z hz
  obtain ⟨U, _, _, hp, hr, _⟩ := hz
  intro v hv
  have hne : a.e z v ≠ 0 := (map_ne_zero_iff _ (a.e z).injective).mpr hv
  obtain ⟨r, s, h1, h2, h3⟩ := hr _ hne
  refine ⟨r, s, (forward_rate_iff a hF hid z v r).mp h1,
    (backward_rate_iff a hF hFi hid z v s).mp h2, ?_⟩
  intro t ht hs
  exact (forward_rate_iff a hF hid z v t).mp (hp t _ (h3 t ht hs) hne).1

end LedrappierYoung.Vertical
