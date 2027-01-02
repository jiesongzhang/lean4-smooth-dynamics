module

public import Billiards.Signed

/-! # Explicit budgets for sampling error and finite-difference bias -/

@[expose] public section
noncomputable section
namespace Billiards.Effective

theorem half_step (n : ℕ) : step (n+1) + step (n+1) = step n := by
  unfold step
  rw [pow_succ,mul_inv]
  ring

theorem loss (m k n : ℕ) :
    (2 / step m)^k * step ((m+1)*k+n) = step n := by
  unfold step
  rw [div_inv_eq_mul,← pow_succ',← pow_mul,pow_add,mul_inv]
  have h : (2:ℝ)^((m+1)*k) ≠ 0 := by positivity
  rw [← mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem bias_budget (b k n : ℕ) :
    (2:ℝ)^b * (k * step (b+k+n)) ≤ step n := by
  have hk : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (step_pos _).le)
    (by positivity : (0:ℝ) ≤ 2^b)).trans
  rw [← mul_assoc,← pow_add]
  unfold step
  rw [pow_add _ (b+k),mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem lipschitz_budget (b n : ℕ) : (2:ℝ)^b * step (b+n) = step n := by
  unfold step
  rw [pow_add,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

end Billiards.Effective
