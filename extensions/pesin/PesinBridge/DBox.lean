module

public import PesinBridge.DOscillationAE
public import PesinBridge.WindowPacking

/-!
# From angular oscillation to the dimension gain in Theorem D

A power lower bound for the supremum on a connected piece gives an
excursion of the section in the ambient metric. Only the section must
be continuous. The angular displacement, the pieces and the oscillation
need no measurability, and the supremum need not be attained.
-/

@[expose] public section

open Filter Topology Real MeasureTheory Set Metric
open scoped ENNReal NNReal MeasureTheory
open SmoothDynamics.GraphPacking SmoothDynamicsErgodic.ReturnWindow

namespace InvariantGraphs.DOscillation

variable {X Z : Type*} [MetricSpace X] [MetricSpace Z] {φ : X → Z} {p : Z → X}
    {K : ℝ≥0} {B : X → ℝ → Set X} {angle : X → X → ℝ} {d a c : ℝ}

/-- The radius may be measured within a leaf. Its ball only needs to
stay inside the ambient ball of the same radius. -/
noncomputable def angleOsc (B : X → ℝ → Set X) (angle : X → X → ℝ)
    (x : X) (r : ℝ) : ℝ :=
  sSup (angle x '' B x r)

theorem excursion_of_angle {x : X} {r L : ℝ}
    (hB : IsPreconnected (B x r) ∧ x ∈ B x r ∧ B x r ⊆ ball x r)
    (hangle : ∀ x y, angle x y ≤ dist (φ x) (φ y))
    (h : L < angleOsc B angle x r) : Excursion φ x r L := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hL⟩ :=
    exists_lt_of_lt_csSup (Set.Nonempty.image (angle x) ⟨x, hB.2.1⟩) h
  exact ⟨_, hB.1, hB.2.1, hB.2.2, y, hy, by rw [dist_comm]; exact hL.le.trans (hangle x y)⟩

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- The dimension estimate uses just the lower power bounds. -/
theorem box_of_angle_powers
    (hφ : Continuous φ) (hp : LipschitzWith K p) (hid : Function.LeftInverse p φ)
    (hvol : μ ≪ (μH[d] : Measure X))
    (hB : ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsPreconnected (B x r) ∧ x ∈ B x r ∧ B x r ⊆ ball x r)
    (hangle : ∀ x y, angle x y ≤ dist (φ x) (φ y))
    (hc : 0 < c) (ha : c < a)
    (lo : ∀ θ : ℝ, 1 - c / a < θ → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      r ^ θ < angleOsc B angle x r) :
    ENNReal.ofReal (d + c / a) ≤ lowerBoxDim (range φ) := by
  have ht := sub_lt_self (1 : ℝ) (div_pos hc (hc.trans ha))
  rw [← sub_sub_cancel (1 : ℝ) (c / a), ← add_sub_assoc]
  apply window_packing hφ hp hid hvol ht
  intro θ hθ _
  filter_upwards [hB, lo θ hθ] with x hx hlo
  filter_upwards [hx, hlo] with r hr hr'
  exact excursion_of_angle hr hangle hr'

/-- A pointwise logarithmic limit implies dimension gain over the base.
For a three-dimensional base take d = 3. -/
theorem box_of_log_limit
    (hφ : Continuous φ) (hp : LipschitzWith K p) (hid : Function.LeftInverse p φ)
    (hvol : μ ≪ (μH[d] : Measure X))
    (hB : ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsPreconnected (B x r) ∧ x ∈ B x r ∧ B x r ⊆ ball x r)
    (hangle : ∀ x y, angle x y ≤ dist (φ x) (φ y))
    (hc : 0 < c) (ha : c < a)
    (hpos : ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < angleOsc B angle x r)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => log (angleOsc B angle x r) / log r)
      (𝓝[>] 0) (𝓝 (1 - c / a))) :
    ENNReal.ofReal (d + c / a) ≤ lowerBoxDim (range φ) := by
  apply box_of_angle_powers hφ hp hid hvol hB hangle hc ha
  intro θ hθ
  filter_upwards [hpos, hlim] with x hpx hx
  filter_upwards [hpx, hx.eventually_lt_const hθ, Ioo_mem_nhdsGT zero_lt_one] with r hp' hl hr
  rw [← log_lt_log_iff (rpow_pos_of_pos hr.1 _) hp', log_rpow hr.1]
  exact (div_lt_iff_of_neg (log_neg hr.1 hr.2)).mp hl

/-- As the limiting exponent is positive, a nonnegative oscillation
is automatically positive at all sufficiently small radii. -/
theorem box_of_angle_limit
    (hφ : Continuous φ) (hp : LipschitzWith K p) (hid : Function.LeftInverse p φ)
    (hvol : μ ≪ (μH[d] : Measure X))
    (hB : ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsPreconnected (B x r) ∧ x ∈ B x r ∧ B x r ⊆ ball x r)
    (hangle : ∀ x y, angle x y ≤ dist (φ x) (φ y))
    (hc : 0 < c) (ha : c < a) (hdiag : ∀ x, 0 ≤ angle x x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => log (angleOsc B angle x r) / log r)
      (𝓝[>] 0) (𝓝 (1 - c / a))) :
    ENNReal.ofReal (d + c / a) ≤ lowerBoxDim (range φ) := by
  refine box_of_log_limit hφ hp hid hvol hB hangle hc ha ?_ hlim
  have ht := sub_pos.mpr ((div_lt_one (hc.trans ha)).mpr ha)
  filter_upwards [hB, hlim] with x hx hlimx
  filter_upwards [hx, hlimx.eventually_const_lt ht] with r hr hl
  have hn : 0 ≤ angleOsc B angle x r :=
    Real.sSup_nonneg' ⟨angle x x, mem_image_of_mem _ hr.2.1, hdiag x⟩
  apply lt_of_le_of_ne hn
  intro he
  rw [← he, log_zero, zero_div] at hl
  exact lt_irrefl _ hl

variable {f : X → X} {Q : Set X} {Ju Jc : X → ℕ → ℝ} {u v : X → ℝ}

/-- For dimension alone one can drop the slope upper bound. The
return-time witness and the two pointwise rates already suffice. -/
theorem box_of_witnesses
    (hφ : Continuous φ) (hp : LipschitzWith K p) (hid : Function.LeftInverse p φ)
    (hvol : μ ≪ (μH[d] : Measure X))
    (hB : ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsPreconnected (B x r) ∧ x ∈ B x r ∧ B x r ⊆ ball x r)
    (hangle : ∀ x y, angle x y ≤ dist (φ x) (φ y))
    (hc : 0 < c) (ha : c < a)
    (he : Ergodic f μ) (hm : MeasurableSet Q) (hQ : 0 < μ Q)
    (hu : ∀ᵐ x ∂μ, Rate (Ju x) a) (hv : ∀ᵐ x ∂μ, Rate (Jc x) c)
    (lo : ∀ᵐ x ∂μ, ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ᶠ n in atTop, f^[n] x ∈ Q → ∀ r : ℝ, C / Ju x n < r →
        δ / (Ju x n / Jc x n) ≤ angleOsc B angle x r) :
    ENNReal.ofReal (d + c / a) ≤ lowerBoxDim (range φ) := by
  apply box_of_angle_powers hφ hp hid hvol hB hangle hc ha
  intro θ hθ
  rw [← div_self (hc.trans ha).ne', ← sub_div] at hθ
  filter_upwards [ae_hit he hm hQ, hu, hv, lo] with x hh hux hvx hx
  obtain ⟨_, _, hC, hδ, hl⟩ := hx
  exact witness_power ha hc.le hux hvx hh hC hδ hl hθ

/-- The full chain from the ergodic line cocycles and the slope and
witness estimates to the lower box bound. -/
theorem box_of_product
    (hφ : Continuous φ) (hp : LipschitzWith K p) (hid : Function.LeftInverse p φ)
    (hvol : μ ≪ (μH[d] : Measure X))
    (hB : ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsPreconnected (B x r) ∧ x ∈ B x r ∧ B x r ⊆ ball x r)
    (hangle : ∀ x y, angle x y ≤ dist (φ x) (φ y))
    (hdiag : ∀ x, 0 ≤ angle x x)
    (he : Ergodic f μ) (hm : MeasurableSet Q) (hQ : 0 < μ Q)
    (hu : ∀ᵐ x ∂μ, 0 < u x) (hv : ∀ᵐ x ∂μ, 0 < v x)
    (hi : Integrable (fun x => log (u x)) μ) (hj : Integrable (fun x => log (v x)) μ)
    (hJu : ∀ᵐ x ∂μ, ∀ n, Ju x n = ∏ i ∈ Finset.range n, u (f^[i] x))
    (hJc : ∀ᵐ x ∂μ, ∀ n, Jc x n = ∏ i ∈ Finset.range n, v (f^[i] x))
    (hc : 0 < ∫ x, log (v x) ∂μ) (ha : (∫ x, log (v x) ∂μ) < ∫ x, log (u x) ∂μ)
    (h : ∀ᵐ x ∂μ, Estimates (fun n => f^[n] x ∈ Q) (Ju x) (Jc x) (angleOsc B angle x)) :
    ENNReal.ofReal (d + (∫ x, log (v x) ∂μ) / (∫ x, log (u x) ∂μ)) ≤
      lowerBoxDim (range φ) :=
  box_of_angle_limit hφ hp hid hvol hB hangle hc ha hdiag
    (ae_log_limit_of_product he hm hQ hu hv hi hj hJu hJc hc.le ha h)

end InvariantGraphs.DOscillation
