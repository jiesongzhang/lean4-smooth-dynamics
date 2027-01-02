module

public import Billiards.OpticsGevreyWeight
public import Billiards.OpticsGevreyKernel

@[expose] public section

/-!
# Bounds at the flat endpoint

Applying the optimization inequality at order j controls the j-th
derivative, and applying it at order j+1 gives a quadratic bound at zero.
This proves smoothness across zero directly from difference quotients.
-/

noncomputable section

open Filter Topology
open scoped ContDiff ENat

namespace Billiards.Optics.Gevrey

def coeff (p : ℕ) := damping / ((2*p).factorial:ℝ)
def factor (p : ℕ) := rootCost (coeff p) p

theorem coeff_pos (p : ℕ) : 0 < coeff p := div_pos damping_pos (by positivity)
theorem factor_pos (p : ℕ) : 0 < factor p := rootCost_pos (coeff_pos _) _

theorem germ_decay {x : ℝ} (hx : 0 < x) (p : ℕ) :
    Real.exp (-(damping*Real.exp x⁻¹)) ≤ Real.exp (-(coeff p * ((x^2)⁻¹)^p)) := by
  rw [Real.exp_le_exp,neg_le_neg_iff,coeff,div_mul_eq_mul_div,mul_div_assoc]
  have hs : ((x^2)⁻¹)^p = (x⁻¹)^(2*p) := by rw [pow_mul,← inv_pow x 2]
  rw [hs]
  exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (x⁻¹) (by positivity) (2*p)) damping_pos.le

theorem germ_jet {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) {p : ℕ} (hp : 1 ≤ p)
    (j m : ℕ) :
    ‖iteratedDeriv j germ x‖ * ((x^2)⁻¹)^m ≤
      (j.factorial:ℝ)*8^j * (factor p ^ (j+m) * ((j+m).factorial:ℝ) ^ (p:ℝ)⁻¹) := by
  have h := optimize (coeff_pos p) hp (by positivity : 0 ≤ (x^2)⁻¹) (j+m)
  refine le_trans (mul_le_mul_of_nonneg_right (cauchy hx hu j) (by positivity)) ?_
  calc
    _ = (j.factorial:ℝ)*8^j * (((x^2)⁻¹)^(j+m) *
        Real.exp (-(damping*Real.exp x⁻¹))) := by
      rw [div_pow,div_div_eq_mul_div,pow_add]
      rw [inv_pow (x^2) j]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left (germ_decay hx p) (by positivity)).trans h

theorem germ_quadratic (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, x ≤ 1 → x ≠ 0 → ‖iteratedDeriv j germ x‖ ≤ M*x^2 := by
  have h := factor_pos 1
  refine ⟨(j.factorial:ℝ)*8^j * (factor 1 ^ (j+1) *
    ((j+1).factorial:ℝ) ^ ((1:ℕ):ℝ)⁻¹),by positivity,?_⟩
  intro x hx hn
  rcases hn.lt_or_gt with hu|hu
  · rw [(germ_neg hu).iteratedDeriv_eq j,iteratedDeriv_const_zero,norm_zero]
    positivity
  · have he := germ_jet hu hx (p := 1) le_rfl j 1
    rw [pow_one,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < x^2)] at he
    exact he

theorem quadratic_derivative {f : ℝ → ℝ} (hf : f 0 = 0) {M : ℝ}
    (h : ∀ x : ℝ, x ≤ 1 → x ≠ 0 → ‖f x‖ ≤ M*x^2) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto]
  simp only [sub_zero,hf,smul_zero]
  have ht : Tendsto (fun x : ℝ => M*‖x‖) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun x : ℝ => M*‖x‖) := continuous_const.mul continuous_norm
    simpa only [norm_zero,mul_zero] using hh.tendsto 0
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with x hx
  by_cases hz : x = 0
  · simp [hz]
  have he := h x (le_of_lt hx) hz
  rw [← sq_abs,← Real.norm_eq_abs] at he
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hz)]
  linarith

theorem germ_zero (j : ℕ) : iteratedDeriv j germ 0 = 0 := by
  induction j with
  | zero => simp [germ]
  | succ j ih =>
    obtain ⟨M,_,hm⟩ := germ_quadratic j
    rw [iteratedDeriv_succ]
    exact (quadratic_derivative ih hm).deriv

theorem germ_smooth : ContDiff ℝ ∞ germ := by
  apply contDiff_of_differentiable_iteratedDeriv (n := ⊤)
  intro m _ x
  by_cases hx : x = 0
  · subst x
    obtain ⟨M,_,hm⟩ := germ_quadratic m
    exact (quadratic_derivative (germ_zero m) hm).differentiableAt
  have hs : ContDiffAt ℝ ∞ (iteratedDeriv m germ) x := by
    induction m with
    | zero => simpa using germ_off_zero hx
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact (ih le_top).derivWithin le_rfl
  exact hs.differentiableAt (by simp)

theorem germ_weight {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : x ≤ 1) (j : ℕ) :
    ‖iteratedDeriv j germ x‖ ≤ weight (max 1 (8*factor p)) (1+(p:ℝ)⁻¹) j := by
  have ht := factor_pos p
  have hn : 0 ≤ max 1 (8*factor p) := by positivity
  rcases lt_trichotomy x 0 with h|h|h
  · rw [(germ_neg h).iteratedDeriv_eq j,iteratedDeriv_const_zero,norm_zero]
    exact weight_nonneg hn _ _
  · rw [h,germ_zero,norm_zero]
    exact weight_nonneg hn _ _
  have he := germ_jet h hx hp j 0
  rw [pow_zero,mul_one,Nat.add_zero] at he
  apply he.trans
  unfold weight
  rw [Real.rpow_add (by positivity : 0 < (j.factorial:ℝ)),Real.rpow_one]
  have hb : (8*factor p)^j ≤ max 1 (8*factor p)^(j+1) :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  rw [mul_pow] at hb
  refine le_trans ?_
    (mul_le_mul_of_nonneg_right hb
      (by positivity : 0 ≤ (j.factorial:ℝ) * (j.factorial:ℝ) ^ (p:ℝ)⁻¹))
  exact le_of_eq (by ring)

end Billiards.Optics.Gevrey
