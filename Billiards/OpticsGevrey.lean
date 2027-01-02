module

public import Mathlib

@[expose] public section

/-!
# The two estimates for simultaneous Gevrey regularity

The first estimate extracts a fractional power of a factorial from
rapid decay. Its proof uses a single term of the exponential series.
The second applies this estimate to the length of a branch at level l.
-/

noncomputable section

namespace Billiards.Optics.Gevrey

def rootCost (c : ℝ) (p : ℕ) := (c⁻¹) ^ (p:ℝ)⁻¹

theorem rootCost_pos {c : ℝ} (hc : 0 < c) (p : ℕ) : 0 < rootCost c p := by
  unfold rootCost
  positivity

/-- A quantitative form of sup u^j exp(-c u^p) ≤ A^j (j!)^(1/p). -/
theorem optimize {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : 1 ≤ p)
    {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    u^j * Real.exp (-(c*u^p)) ≤ rootCost c p ^ j * (j.factorial:ℝ) ^ (p:ℝ)⁻¹ := by
  let t := c * u^p
  have ht : 0 ≤ t := by unfold t; positivity
  have hfac : 0 < (j.factorial:ℝ) := by positivity
  have h₁ : t^j ≤ Real.exp t * (j.factorial:ℝ) :=
    (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp t ht j)
  have h₂ : Real.exp t ≤ (Real.exp t)^p :=
    le_self_pow₀ (Real.one_le_exp_iff.mpr ht) (by omega)
  have h₃ : (u^j * Real.exp (-t))^p ≤ c⁻¹ ^ j * (j.factorial:ℝ) := by
    rw [mul_pow,Real.exp_neg,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have he : (u^j)^p = c⁻¹ ^ j * t^j := by
      rw [← mul_pow,show c⁻¹ * t = u^p by unfold t; rw [inv_mul_cancel_left₀ hc.ne'],
        ← pow_mul,← pow_mul,Nat.mul_comm]
    rw [he]
    have ha := h₁.trans (mul_le_mul_of_nonneg_right h₂ hfac.le)
    exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ c⁻¹ ^ j)).trans_eq (by ring)
  have h₄ : (rootCost c p ^ j * (j.factorial:ℝ) ^ (p:ℝ)⁻¹)^p =
      c⁻¹ ^ j * (j.factorial:ℝ) := by
    rw [mul_pow,← pow_mul,Nat.mul_comm j p,pow_mul,rootCost,
      Real.rpow_inv_natCast_pow (by positivity) (by omega),
      Real.rpow_inv_natCast_pow hfac.le (by omega)]
  have hr := rootCost_pos hc p
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : p ≠ 0)).mp
    (h₃.trans_eq h₄.symm)

def depth (l : ℕ) : ℕ := 2^(l^2)

def gain (p : ℕ) := max ((2:ℝ)^p) (rootCost (Real.log 2) p)

theorem gain_ge (p : ℕ) : 1 ≤ gain p :=
  le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (le_max_left _ _)

theorem fact_ge (j : ℕ) : 1 ≤ (j.factorial:ℝ) := by
  exact_mod_cast (show 1 ≤ j.factorial from Nat.factorial_pos j)

theorem factor_ge (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 1 ≤ (j.factorial:ℝ)^s :=
  Real.one_le_rpow (fact_ge j) hs

theorem saving {p : ℕ} (hp : 1 ≤ p) (j l : ℕ) :
    (2:ℝ)^(j*l) / 2^(depth l) ≤ gain p ^ j * (j.factorial:ℝ) ^ (p:ℝ)⁻¹ := by
  rw [Nat.mul_comm j l, pow_mul]
  have hg : 0 ≤ gain p := zero_le_one.trans (gain_ge _)
  by_cases h : l < p
  · have ht : (2:ℝ)^l ≤ gain p :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.le).trans (le_max_left _ _)
    exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
      ((pow_le_pow_left₀ (by positivity) ht j).trans
        (le_mul_of_one_le_right (by positivity) (factor_ge j (by positivity))))
  · have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hs : ((2:ℝ)^l)^p ≤ (depth l:ℝ) := by
      unfold depth
      push_cast
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith [show p ≤ l by omega])
    have he : ((2:ℝ) ^ depth l)⁻¹ ≤ Real.exp (-(Real.log 2 * ((2:ℝ)^l)^p)) := by
      rw [Real.exp_neg]
      have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hc.le)
      rw [mul_comm (Real.log 2) (depth l:ℝ),Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0:ℝ) < 2)] at hh
      exact (inv_anti₀ (Real.exp_pos _) hh)
    have hr := rootCost_pos hc p
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((2:ℝ)^l)^j)).trans
      ((optimize hc hp (by positivity : 0 ≤ (2:ℝ)^l) j).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (le_max_right _ _) j)
          (by positivity)))

end Billiards.Optics.Gevrey
