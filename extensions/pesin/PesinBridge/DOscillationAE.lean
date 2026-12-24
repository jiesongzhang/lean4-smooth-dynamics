module

public import PesinBridge.DOscillation
public import SmoothDynamics.PartialGrowth

/-!
# Almost-everywhere logarithmic oscillation for line cocycles

Ergodicity supplies both the return windows and the line growth rates.
All geometric constants and the cutoff time in the slope and witness
estimates may depend on the initial point, without any measurability
assumption on their choice.
-/

@[expose] public section

open Filter Topology Real MeasureTheory ErgodicTheory
open SmoothDynamics.GrowthTransport SmoothDynamicsErgodic.ReturnWindow

namespace InvariantGraphs.DOscillation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → X} {j u v : X → ℝ} {J Ju Jc : X → ℕ → ℝ}
    {Q : Set X} {a c : ℝ} {ω : X → ℝ → ℝ}

/-- Conversion from the logarithmic convention of the projective cocycle. -/
theorem Rate.of_hasRate {z : ℕ → ℝ} (hpos : ∀ n, 0 < z n) (h : HasRate z a) :
    Rate z a :=
  ⟨hpos, h.tendsto_log_div⟩

theorem Rate.hasRate {z : ℕ → ℝ} (h : Rate z a) : HasRate z a := by
  refine ⟨Eventually.of_forall h.pos, ?_⟩
  simpa only [← div_eq_inv_mul] using h.limit

/-- The one-step log Jacobian only needs to be integrable, and its
positivity and product identities are only needed almost everywhere. -/
theorem ae_rate_product (he : Ergodic f μ) (hpos : ∀ᵐ x ∂μ, 0 < j x)
    (hint : Integrable (fun x => log (j x)) μ)
    (hprod : ∀ᵐ x ∂μ, ∀ n, J x n = ∏ i ∈ Finset.range n, j (f^[i] x)) :
    ∀ᵐ x ∂μ, Rate (J x) (∫ y, log (j y) ∂μ) := by
  have hp : ∀ᵐ x ∂μ, ∀ i : ℕ, 0 < j (f^[i] x) :=
    ae_all_iff.mpr fun i => (he.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae hpos
  filter_upwards [tendsto_birkhoffAverage_ae_integral he hint, hp, hprod] with x hx hp' heq
  have h (n : ℕ) : 0 < J x n := by
    rw [heq n]
    exact Finset.prod_pos fun i _ => hp' i
  refine Rate.of_hasRate h ⟨Eventually.of_forall h, hx.congr' ?_⟩
  filter_upwards with n
  rw [heq n, log_prod (fun i _ => (hp' i).ne')]
  rfl

/-- The geometric input at a fixed point, with eventual estimates
on returns to the chosen block. -/
def Estimates (P : ℕ → Prop) (U V : ℕ → ℝ) (w : ℝ → ℝ) : Prop :=
  ∃ C δ K η : ℝ, 0 < C ∧ 0 < δ ∧ 0 < K ∧ 0 < η ∧
    (∀ᶠ n in atTop, P n → ∀ r : ℝ, C / U n < r → δ / (U n / V n) ≤ w r) ∧
    (∀ᶠ n in atTop, P n → ∀ r : ℝ, 0 < r → r * U n ≤ η →
      w r ≤ K * (r + 1 / (U n / V n) + r * ∑ i ∈ Finset.range n, V i))

theorem ae_log_limit (he : Ergodic f μ) (hm : MeasurableSet Q) (hp : 0 < μ Q)
    (hc : 0 ≤ c) (ha : c < a) (hu : ∀ᵐ x ∂μ, Rate (Ju x) a)
    (hv : ∀ᵐ x ∂μ, Rate (Jc x) c)
    (h : ∀ᵐ x ∂μ, Estimates (fun n => f^[n] x ∈ Q) (Ju x) (Jc x) (ω x)) :
    ∀ᵐ x ∂μ, Tendsto (fun r => log (ω x r) / log r) (𝓝[>] 0) (𝓝 (1 - c / a)) := by
  filter_upwards [ae_hit he hm hp, hu, hv, h] with x hh hux hvx hx
  obtain ⟨_, _, _, _, hC, hδ, hK, hη, lo, hi⟩ := hx
  exact log_limit_of_rates hc ha hux hvx hh hh hC hδ hK hη lo hi

/-- No separate Birkhoff or return-time assumptions are needed. -/
theorem ae_log_limit_of_product (he : Ergodic f μ) (hm : MeasurableSet Q) (hp : 0 < μ Q)
    (hu : ∀ᵐ x ∂μ, 0 < u x) (hv : ∀ᵐ x ∂μ, 0 < v x)
    (hi : Integrable (fun x => log (u x)) μ) (hj : Integrable (fun x => log (v x)) μ)
    (hJu : ∀ᵐ x ∂μ, ∀ n, Ju x n = ∏ i ∈ Finset.range n, u (f^[i] x))
    (hJc : ∀ᵐ x ∂μ, ∀ n, Jc x n = ∏ i ∈ Finset.range n, v (f^[i] x))
    (hc : 0 ≤ ∫ x, log (v x) ∂μ) (ha : (∫ x, log (v x) ∂μ) < ∫ x, log (u x) ∂μ)
    (h : ∀ᵐ x ∂μ, Estimates (fun n => f^[n] x ∈ Q) (Ju x) (Jc x) (ω x)) :
    ∀ᵐ x ∂μ, Tendsto (fun r => log (ω x r) / log r) (𝓝[>] 0)
      (𝓝 (1 - (∫ x, log (v x) ∂μ) / (∫ x, log (u x) ∂μ))) :=
  ae_log_limit he hm hp hc ha (ae_rate_product he hu hi hJu) (ae_rate_product he hv hj hJc) h

end InvariantGraphs.DOscillation
