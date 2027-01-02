module

public import Billiards.OpticsGevrey

@[expose] public section

/-!
# Uniform derivative weights and their products

The constants may depend on the order s but the function is fixed.
We keep the extra power of the constant so that all estimates also
apply to the zeroth derivative.
-/

noncomputable section

open scoped ContDiff ENat

namespace Billiards.Optics.Gevrey

def weight (C s : ℝ) (j : ℕ) : ℝ :=
  C^(j+1) * (j.factorial:ℝ)^s

def Order (s : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ x : ℝ, ‖iteratedDeriv j g x‖ ≤ weight C s j

structure AllOrders (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  order : ∀ s : ℝ, 1 < s → Order s g

variable {C D s t : ℝ}

theorem weight_nonneg (h : 0 ≤ C) (s : ℝ) (j : ℕ) : 0 ≤ weight C s j := by
  unfold weight
  positivity

theorem weight_mono (hc : 0 ≤ C) (h : C ≤ D) (hs : s ≤ t) (j : ℕ) :
    weight C s j ≤ weight D t j :=
  mul_le_mul (pow_le_pow_left₀ hc h _) (Real.rpow_le_rpow_of_exponent_le (fact_ge j) hs)
    (by positivity) (pow_nonneg (hc.trans h) _)

theorem product_bound (hC : 1 ≤ C) (hD : 1 ≤ D) (hs : 0 ≤ s)
    {i j : ℕ} (hi : i ≤ j) :
    weight C s i * weight D s (j-i) ≤ weight (C*D) s j := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hd : 0 < D := zero_lt_one.trans_le hD
  have he : (i.factorial:ℝ) * ((j-i).factorial:ℝ) ≤ (j.factorial:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos j)
      (Nat.factorial_mul_factorial_dvd_factorial hi)
  unfold weight
  rw [mul_mul_mul_comm,mul_pow,← Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_right₀ hC (by omega)) (pow_le_pow_right₀ hD (by omega))
      (by positivity) (by positivity))
    (Real.rpow_le_rpow (by positivity) he hs) (by positivity) (by positivity)

theorem leibniz_bound (hC : 1 ≤ C) (hD : 1 ≤ D) (hs : 0 ≤ s) (j : ℕ) :
    (∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) * weight C s i * weight D s (j-i))
      ≤ weight (2*(C*D)) s j := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hd : 0 < D := zero_lt_one.trans_le hD
  have he : (∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) * weight (C*D) s j := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (product_bound hC hD hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (Nat.cast_nonneg _)
    _ = 2^j * weight (C*D) s j := by rw [← Finset.sum_mul,he]
    _ ≤ 2^(j+1) * weight (C*D) s j := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (weight_nonneg (by positivity) _ _)
    _ = _ := by unfold weight; rw [mul_pow (2:ℝ),mul_assoc]

theorem scaled_mul {x : ℝ} {f g : ℝ → ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hs : 0 ≤ s)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h₁ : ∀ j, ‖iteratedDeriv j f x‖ ≤ weight C s j * (a*r^j))
    (h₂ : ∀ j, ‖iteratedDeriv j g x‖ ≤ weight D s j * (b*r^j)) (j : ℕ) :
    ‖iteratedDeriv j (f*g) x‖ ≤ weight (2*(C*D)) s j * (a*b*r^j) := by
  have he : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)
  rw [iteratedDeriv_mul (hf.of_le he) (hg.of_le he)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (leibniz_bound hC hD hs j)
    (by positivity : 0 ≤ a*b*r^j))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [norm_mul,norm_mul,Real.norm_natCast]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i) (Nat.cast_nonneg (j.choose i)))
    (h₂ (j-i)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (h₁ i)))) ?_
  rw [show r^j = r^i*r^(j-i) by rw [← pow_add,Nat.add_sub_of_le hi']]
  exact le_of_eq (by ring)

theorem AllOrders.mul {f g : ℝ → ℝ} (hf : AllOrders f) (hg : AllOrders g) :
    AllOrders (f*g) := by
  refine ⟨hf.smooth.mul hg.smooth,?_⟩
  intro s hs
  obtain ⟨C,hC,h₁⟩ := hf.order s hs
  obtain ⟨D,hD,h₂⟩ := hg.order s hs
  refine ⟨2*(C*D),by nlinarith [one_le_mul_of_one_le_of_one_le hC hD],?_⟩
  intro j x
  have hm := scaled_mul hC hD (by linarith : 0 ≤ s)
    (hf.smooth.contDiffAt (x := x)) hg.smooth.contDiffAt
    (a := 1) (b := 1) (r := 1) zero_le_one zero_le_one zero_le_one
    (fun i => by simpa using h₁ i x) (fun i => by simpa using h₂ i x) j
  simpa using hm

theorem inverse_small {t : ℝ} (ht : 0 < t) :
    ∃ p : ℕ, 1 ≤ p ∧ (p:ℝ)⁻¹ ≤ t := by
  obtain ⟨p,hp⟩ := exists_nat_gt (1/t)
  have h : 0 < (p:ℝ) := lt_trans (by positivity) hp
  have hp' : 0 < p := by exact_mod_cast h
  refine ⟨p,hp',?_⟩
  rw [inv_eq_one_div,div_le_iff₀ h]
  linarith [(div_lt_iff₀ ht).mp hp]

end Billiards.Optics.Gevrey
