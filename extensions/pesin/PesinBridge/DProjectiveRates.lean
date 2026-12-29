module

public import PesinBridge.DProjectiveChart
public import SmoothDynamics.PartialGrowth

/-!
# Vertical rates along an orbit of the center section

Only the three forward growth limits on the invariant lines enter the
calculation. Individual line expansions and orientations may vary at
every step. The rate argument adapts SWSlopeVertical.lean in the
JZM 2612.0001 project to derivatives of the actual projective iterate.
-/

@[expose] public section

open Filter SmoothDynamics.GrowthTransport
open InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective

namespace InvariantGraphs.CenterProjective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℕ → W ≃L[ℝ] W} {e : ℕ → H ≃L[ℝ] W} {d : ℕ → Fin 3 → ℝ}
    {s c a : ℝ}

/-- Forward Lyapunov exponent on the i-th invariant line. -/
def LineRate (A : ℕ → W ≃L[ℝ] W) (e : ℕ → H ≃L[ℝ] W) (i : Fin 3) (r : ℝ) : Prop :=
  HasRate (fun n => ‖forward A n (e 0 (axis i))‖) r

/-- All rates obtained on nonzero slope vectors. -/
def spectrum (v : V → ℕ → ℝ) : Set ℝ :=
  {r | ∃ w : V, w ≠ 0 ∧ HasRate (v w) r}

def chartRates (A : ℕ → W ≃L[ℝ] W) (e : ℕ → H ≃L[ℝ] W) : Set ℝ :=
  spectrum fun w n => ‖fderiv ℝ (inChart A e n) 0 w‖

theorem spectrum_of_cases {v : V → ℕ → ℝ}
    (h : ∀ w : V, w ≠ 0 → HasRate (v w) (if w.2 = 0 then s else a)) :
    spectrum v = {s, a} := by
  apply Set.Subset.antisymm
  · rintro r ⟨w, hw, hr⟩
    rw [tendsto_nhds_unique hr.2 (h w hw).2]
    split <;> simp
  · rw [Set.pair_subset_iff]
    exact ⟨⟨(1,0), by simp, by simpa using h (1,0) (by simp)⟩,
      ⟨(0,1), by simp, by simpa using h (0,1) (by simp)⟩⟩

private theorem rate_eq {u v : ℕ → ℝ} (h : HasRate u a)
    (he : ∀ᶠ n in atTop, u n = v n) : HasRate v a := by
  constructor
  · filter_upwards [he,h.1] with n he' hn
    rwa [← he']
  · refine h.2.congr' ?_
    filter_upwards [he] with n hn
    rw [hn]

private theorem rate_max {u v : ℕ → ℝ} (h : HasRate u s) (k : HasRate v a)
    (hlt : s < a) : HasRate (fun n => max (u n) (v n)) a := by
  have hc := ((h.div k).tendsto_zero (sub_neg.mpr hlt)).eventually_lt_const zero_lt_one
  refine rate_eq k ?_
  filter_upwards [hc,k.1] with n hn hn'
  exact (max_eq_right ((div_lt_one hn').mp hn).le).symm

theorem InvariantFrame.norm_derivative (h : InvariantFrame A e d) (n : ℕ) (w : V) :
    ‖fderiv ℝ (inChart A e n) 0 w‖ =
      max (‖forward A n (e 0 (axis 0))‖ / ‖forward A n (e 0 (axis 1))‖ * |w.1|)
        (‖forward A n (e 0 (axis 2))‖ / ‖forward A n (e 0 (axis 1))‖ * |w.2|) := by
  simp only [h.derivative, induced, diagonal_apply, Prod.norm_def, Real.norm_eq_abs,
    abs_mul, abs_div, h.coeff_norm]

theorem InvariantFrame.vector_rate (h : InvariantFrame A e d)
    (hs : LineRate A e 0 s) (hc : LineRate A e 1 c) (hu : LineRate A e 2 a)
    (hsa : s < a) (w : V) (hw : w ≠ 0) :
    HasRate (fun n => ‖fderiv ℝ (inChart A e n) 0 w‖) (if w.2 = 0 then s-c else a-c) := by
  unfold LineRate at hs hc hu
  split
  · next h₂ =>
      have h₁ : w.1 ≠ 0 := fun he => hw (Prod.ext he h₂)
      have ht := (hs.div hc).mul (hasRate_const (abs_pos.mpr h₁))
      rw [add_zero] at ht
      refine rate_eq ht ?_
      filter_upwards [ht.1] with n hn
      rw [h.norm_derivative, h₂, abs_zero, mul_zero, max_eq_left hn.le]
  · next h₂ =>
      have ht := (hu.div hc).mul (hasRate_const (abs_pos.mpr h₂))
      rw [add_zero] at ht
      by_cases hv : w.1 = 0
      · refine rate_eq ht ?_
        filter_upwards [ht.1] with n hn
        rw [h.norm_derivative, hv, abs_zero, mul_zero, max_eq_right hn.le]
      · have ht' := (hs.div hc).mul (hasRate_const (abs_pos.mpr hv))
        rw [add_zero] at ht'
        exact rate_eq (rate_max ht' ht (sub_lt_sub_right hsa c))
          (Eventually.of_forall fun n => (h.norm_derivative n w).symm)

/-- The moving slope derivative has just two exponents. -/
theorem InvariantFrame.chart_rates (h : InvariantFrame A e d)
    (hs : LineRate A e 0 s) (hc : LineRate A e 1 c) (hu : LineRate A e 2 a)
    (hsa : s < a) : chartRates A e = {s-c, a-c} :=
  spectrum_of_cases (h.vector_rate hs hc hu hsa)

end

end InvariantGraphs.CenterProjective
