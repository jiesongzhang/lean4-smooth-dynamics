import PesinBridge.CLength
import PesinBridge.WindowPacking
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic oscillation bounds and packing on fast leaves

The logarithmic passage below is adapted from `Oscillation.Band` and
`Oscillation.band` in `Selection.lean` of the JZM 2612.0001 Lean project.
It passes to a common full set by approaching both endpoints along
sequences. The oscillation here uses the intrinsic leaf balls.
-/

open Filter Set MeasureTheory Metric Real
open scoped Topology NNReal ENNReal MeasureTheory
open SmoothDynamics.GraphPacking

namespace InvariantGraphs

section Logarithmic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ω : X → ℝ → ℝ}

/-- Keep the limiting inequalities and the exact-limit consequence together. -/
def CBand (u : ℝ → ℝ) (l h : ℝ) : Prop :=
  let z := fun r => log (u r) / log r
  l ≤ liminf z (𝓝[>] 0) ∧ liminf z (𝓝[>] 0) ≤ limsup z (𝓝[>] 0) ∧
    limsup z (𝓝[>] 0) ≤ h ∧ (l = h → Tendsto z (𝓝[>] 0) (𝓝 h))

/-- Power estimates give both logarithmic bounds on a common full set. -/
theorem cBand_of_powers {l h : ℝ}
    (lo : ∀ θ : ℝ, h < θ → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ θ < ω x r)
    (hi : ∀ θ : ℝ, θ < l → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, ω x r < r ^ θ) :
    ∀ᵐ x ∂μ, CBand (ω x) l h := by
  obtain ⟨a, _, ha, ta⟩ := exists_seq_strictMono_tendsto l
  obtain ⟨b, _, hb, tb⟩ := exists_seq_strictAnti_tendsto h
  filter_upwards [ae_all_iff.mpr (fun i => lo _ (hb i)), ae_all_iff.mpr (fun i => hi _ (ha i))]
    with x hx hy
  let z := fun r => log (ω x r) / log r
  have hbnd (i : ℕ) : ∀ᶠ r : ℝ in 𝓝[>] 0, a i < z r ∧ z r < b i := by
    filter_upwards [hx i, hy i, Ioo_mem_nhdsGT zero_lt_one] with r hr hr' hrr
    have hp := (rpow_pos_of_pos hrr.1 _).trans hr
    have h1 := log_lt_log hp hr'
    have h2 := log_lt_log (rpow_pos_of_pos hrr.1 _) hr
    rw [log_rpow hrr.1] at h1 h2
    exact ⟨(lt_div_iff_of_neg (log_neg hrr.1 hrr.2)).mpr h1,
      (div_lt_iff_of_neg (log_neg hrr.1 hrr.2)).mpr h2⟩
  have h₁ := isBoundedUnder_of_eventually_ge ((hbnd 0).mono fun _ h => h.1.le)
  have h₂ := isBoundedUnder_of_eventually_le ((hbnd 0).mono fun _ h => h.2.le)
  refine ⟨le_of_tendsto' ta (fun i => le_liminf_of_le h₂.isCoboundedUnder_ge
      ((hbnd i).mono fun _ h => h.1.le)), liminf_le_limsup h₂ h₁,
    ge_of_tendsto' tb (fun i => limsup_le_of_le h₁.isCoboundedUnder_le
      ((hbnd i).mono fun _ h => h.2.le)), fun he => ?_⟩
  subst l
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨i, hi⟩ := (ta.eventually_const_lt hc).exists
    exact (hbnd i).mono fun _ hr => hi.trans hr.1
  · intro c hc
    obtain ⟨i, hi⟩ := (tb.eventually_lt_const hc).exists
    exact (hbnd i).mono fun _ hr => hr.2.trans hi

end Logarithmic

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X ≃ X} {t d γ a A : ℝ}
  {φ : X → Y} {proj : Y → X} {K : ℝ≥0} {x y : X} {r : ℝ}

/-- The oscillation includes the displacement of the base point. -/
noncomputable def leafOscillation (f : X ≃ X) (t : ℝ) (φ : X → Y) (x : X) (r : ℝ) : ℝ :=
  sSup ((fun y => dist (φ x) (φ y)) '' leafBall f t r x)

theorem leafOscillation_le {b : ℝ} (hr : 0 < r)
    (h : ∀ y ∈ leafBall f t r x, dist (φ x) (φ y) ≤ b) :
    leafOscillation f t φ x r ≤ b :=
  csSup_le (Set.Nonempty.image _ ⟨x, mem_leafBall_self hr⟩) (forall_mem_image.mpr h)

theorem dist_le_leafOscillation [CompactSpace Y] (hy : y ∈ leafBall f t r x) :
    dist (φ x) (φ y) ≤ leafOscillation f t φ x r := by
  refine le_csSup ⟨Metric.diam (univ : Set Y), ?_⟩ (mem_image_of_mem _ hy)
  rintro _ ⟨z, _, rfl⟩
  exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

variable [CompactSpace Y] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Intrinsic power witnesses give the band and the box dimension bound
with the same exponent. If γ vanishes, continuity suffices for the
upper estimates at every strictly negative exponent. -/
theorem oscillation_band_packing (hφ : Continuous φ) (hp : LipschitzWith K proj)
    (hid : Function.LeftInverse proj φ) (hvol : μ ≪ (μH[d] : Measure X))
    (ha : 0 < a) (_haA : a ≤ A) (hγ : 0 ≤ γ) (hγa : γ < a)
    (lo : ∀ θ : ℝ, γ/a < θ → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ y ∈ leafBall f t r x, r ^ θ < dist (φ x) (φ y))
    (hi : 0 < γ → ∀ θ : ℝ, θ < γ/A → ∃ θ' > θ, ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ y ∈ leafBall f t r x, dist (φ x) (φ y) ≤ r ^ θ') :
    (∀ᵐ x ∂μ, CBand (leafOscillation f t φ x) (γ/A) (γ/a)) ∧
    ENNReal.ofReal (d + 1 - γ/a) ≤ lowerBoxDim (range φ) := by
  constructor
  · apply cBand_of_powers
    · intro θ hθ
      filter_upwards [lo θ hθ] with x hx
      filter_upwards [hx] with r hr
      obtain ⟨y, hy, hd⟩ := hr
      exact hd.trans_le (dist_le_leafOscillation hy)
    · intro θ hθ
      rcases hγ.eq_or_lt with he | hpos
      · rw [← he, zero_div] at hθ
        refine ae_of_all _ fun x => ?_
        obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := x)) 1 one_pos
        filter_upwards [Ioo_mem_nhdsGT (lt_min hδ zero_lt_one)] with r hr
        obtain ⟨hrδ,hr₁⟩ := lt_min_iff.mp hr.2
        have hle : leafOscillation f t φ x r ≤ 1 := by
          refine leafOscillation_le hr.1 fun y hy => ?_
          rw [dist_comm]
          exact (hb (by rw [dist_comm]; exact (leafBall_dist_lt hy).trans hrδ)).le
        exact hle.trans_lt (by simpa using rpow_lt_rpow_of_exponent_gt hr.1 hr₁ hθ)
      · obtain ⟨θ', ht, ht'⟩ := hi hpos θ hθ
        filter_upwards [ht'] with x hx
        filter_upwards [hx, Ioo_mem_nhdsGT zero_lt_one] with r hr hr'
        exact (leafOscillation_le hr'.1 hr).trans_lt
          (rpow_lt_rpow_of_exponent_gt hr'.1 hr'.2 ht)
  · refine window_packing hφ hp hid hvol ((div_lt_one ha).mpr hγa) ?_
    intro θ hθ _
    filter_upwards [lo θ hθ] with x hx
    filter_upwards [hx] with r hr
    obtain ⟨y, hy, hd⟩ := hr
    obtain ⟨U,hU,hc,hxU,hyU⟩ := leafBall_preconnected hy
    refine ⟨U, hc, hxU, fun z hz => ?_, y, hyU, by rw [dist_comm]; exact hd.le⟩
    rw [mem_ball,dist_comm]
    exact leafBall_dist_lt (hU hz)

end InvariantGraphs
