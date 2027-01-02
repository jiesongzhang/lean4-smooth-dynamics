module

public import Billiards.Precision

@[expose] public section

/-!
# Error bounds for the repeated-squaring algorithm on the unit circle

The normalized initial angle is approximated by a first-order polynomial.
Each squaring loses at most a factor of three while the error is at most
one. Every three halvings therefore gain at least one bit of precision.
-/

namespace Billiards.Effective

def size (d : Number) : ℕ := d.1 + d.2.1
def rounds (d : Number) (n : ℕ) : ℕ := 3 * (2*size d + n)

theorem size_bound (d : Number) : |real d| ≤ 2^(size d) := by
  have hh : |(d.1:ℝ) - d.2.1| ≤ size d := by
    rw [abs_le,size,Nat.cast_add]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d.1,Nat.cast_nonneg (α := ℝ) d.2.1]
  have hp : ((2:ℝ)^d.2.2)⁻¹ ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))
  rw [real,abs_mul,abs_of_pos (by positivity : 0 < ((2:ℝ)^d.2.2)⁻¹)]
  refine (mul_le_of_le_one_right (abs_nonneg _) hp).trans (hh.trans ?_)
  exact_mod_cast (Nat.lt_two_pow_self (n := size d)).le

theorem round_budget (d : Number) (n : ℕ) :
    (3:ℝ)^(rounds d n) * |real d * step (rounds d n)|^2 ≤ step n := by
  let k := 2*size d + n
  have he : (3:ℝ)^(3*k) * (step (3*k))^2 ≤ step k := by
    rw [step,step,pow_mul (3:ℝ),pow_mul (2:ℝ) 3,← inv_pow,
      ← pow_mul ((2:ℝ)^3)⁻¹ k 2,Nat.mul_comm k 2,
      pow_mul ((2:ℝ)^3)⁻¹ 2 k,← mul_pow,← inv_pow (2:ℝ) k]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) k
  have hh : |real d|^2 ≤ 2^(2*size d) := by
    rw [Nat.mul_comm 2,pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (size_bound _) _
  rw [abs_mul,abs_of_pos (step_pos _),mul_pow,mul_left_comm]
  exact (mul_le_mul hh he (by positivity) (by positivity)).trans_eq
    (lipschitz_budget (2*size d) n)

end Billiards.Effective
