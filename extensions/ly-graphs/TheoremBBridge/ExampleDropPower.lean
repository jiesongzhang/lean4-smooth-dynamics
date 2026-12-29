import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Converting repeated loss of mass to a power bound

Stop at the first scale where the contraction hypothesis no longer
applies. The power of the current scale in the inductive estimate is
chosen to absorb exactly one factor k at each step.
-/

open Filter Real
open scoped Topology

namespace LedrappierYoung.Oscillation

theorem drop_power {D A : ℝ} (hA : 0 < A) {θ δ k K : ℝ} (hθ : 0 < θ) (ht : θ < 1) (hδ : 0 < δ) (hs : δ < 1)
    (hk : 0 < k) (hl : k < 1) (hK : 0 < K) :
    ∃ d C ε : ℝ, D < d ∧ 0 < C ∧ 0 < ε ∧
      ∀ r : ℝ, 0 < r → r < ε → ∀ f : ℝ → ℝ, f r ≤ A * r ^ D →
        (∀ R : ℝ, 0 < R → R ≤ r → r ≤ K * R ^ θ → f (δ * R) ≤ k * f R) →
        ∃ R : ℝ, 0 < R ∧ f R ≤ C * r ^ d := by
  let σ := log k / (θ * log δ)
  have hden := mul_neg_of_pos_of_neg hθ (log_neg hδ hs)
  have hσ : 0 < σ := div_pos_of_neg_of_neg (log_neg hk hl) hden
  have heq : (δ ^ θ) ^ σ = k := by
    rw [rpow_def_of_pos (rpow_pos_of_pos hδ θ),log_rpow hδ]
    unfold σ
    rw [mul_div_cancel₀ _ hden.ne,exp_log hk]
  refine ⟨D + (1 - θ) * σ,A / K ^ σ,1,
    lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ht) hσ),by positivity,one_pos,?_⟩
  intro r hr _ f hf hstep
  have hv : Tendsto (fun n : ℕ => K * (δ ^ n * r) ^ θ) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ.le hs).mul_const r
    simpa only [zero_mul,zero_rpow hθ.ne',mul_zero] using
      (hh.rpow_const (Or.inr hθ.le)).const_mul K
  have hstop : ∃ n : ℕ, K * (δ ^ n * r) ^ θ < r :=
    (hv.eventually (gt_mem_nhds hr)).exists
  let n := Nat.find hstop
  have hiter (j : ℕ) (hj : j ≤ n) :
      f (δ ^ j * r) ≤ A * r ^ (D - θ * σ) * ((δ ^ j * r) ^ θ) ^ σ := by
    induction j with
    | zero =>
      rw [pow_zero,one_mul,← rpow_mul hr.le,mul_assoc,← rpow_add hr,sub_add_cancel]
      exact hf
    | succ j ih =>
      have hj' : j < n := hj
      have hR : 0 < δ ^ j * r := by positivity
      have hb : δ ^ j * r ≤ r := mul_le_of_le_one_left hr.le (pow_le_one₀ hδ.le hs.le)
      have hh := hstep _ hR hb (not_lt.mp (Nat.find_min hstop hj'))
      rw [pow_succ',mul_assoc]
      refine (hh.trans (mul_le_mul_of_nonneg_left (ih hj'.le) hk.le)).trans_eq ?_
      rw [mul_rpow hδ.le hR.le,mul_rpow (rpow_pos_of_pos hδ θ).le
        (rpow_pos_of_pos hR θ).le,heq]
      ring
  have hR : 0 < δ ^ n * r := by positivity
  have hu : (δ ^ n * r) ^ θ ≤ r / K := (le_div_iff₀' hK).mpr (Nat.find_spec hstop).le
  refine ⟨δ ^ n * r,hR,(hiter n le_rfl).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (rpow_pos_of_pos hR θ).le hu hσ.le)
    (by positivity : 0 ≤ A * r ^ (D - θ * σ))).trans_eq ?_
  rw [div_rpow hr.le hK.le,show D + (1 - θ) * σ = (D - θ * σ) + σ by ring,rpow_add hr]
  ring

/-- Use β as the radius exponent of the target ball, keeping the initial base
scale equal to r. Raising the step condition to β recovers the desired one. -/
theorem drop_exponent {D A : ℝ} (hA : 0 < A) {θ δ k K : ℝ} (hθ : 0 < θ)
    {β : ℝ} (ht : θ < β) (hδ : 0 < δ) (hs : δ < 1)
    (hk : 0 < k) (hl : k < 1) (hK : 0 < K) :
    ∃ d C ε : ℝ, D < d ∧ 0 < C ∧ 0 < ε ∧
      ∀ r : ℝ, 0 < r → r < ε → ∀ f : ℝ → ℝ, f r ≤ A * r ^ D →
        (∀ R : ℝ, 0 < R → R ≤ r → r ^ β ≤ K * R ^ θ → f (δ * R) ≤ k * f R) →
        ∃ R : ℝ, 0 < R ∧ f R ≤ C * r ^ d := by
  have hβ := hθ.trans ht
  obtain ⟨d,C,ε,hd,hC,hε,h⟩ := drop_power (D := D) hA (div_pos hθ hβ)
    ((div_lt_one hβ).mpr ht) hδ hs hk hl (rpow_pos_of_pos hK β⁻¹)
  refine ⟨d,C,ε,hd,hC,hε,fun r hr hr' f hf hstep => h r hr hr' f hf ?_⟩
  intro R hR hR' hu
  refine hstep R hR hR' ((rpow_le_rpow hr.le hu hβ.le).trans_eq ?_)
  rw [mul_rpow (rpow_pos_of_pos hK _).le (rpow_pos_of_pos hR _).le,
    ← rpow_mul hK.le,← rpow_mul hR.le,inv_mul_cancel₀ hβ.ne',rpow_one,
    div_mul_cancel₀ _ hβ.ne']

end LedrappierYoung.Oscillation
