module

public import Billiards.OpticsGevreyDensity

@[expose] public section

/-!
# A transition of every Gevrey order

Integration raises the derivative index by one. The extra factor
of the constant in the derivative weights absorbs the normalization.
-/

noncomputable section

open scoped ContDiff

namespace Billiards.Optics.Gevrey

def transition (x : ℝ) := mass⁻¹ * Rounding.primitive density x

theorem transition_smooth : ContDiff ℝ ∞ transition :=
  contDiff_const.mul (Rounding.primitive_smooth density_smooth)

theorem transition_deriv (x : ℝ) :
    HasDerivAt transition (mass⁻¹*density x) x :=
  (Rounding.primitive_deriv density_smooth.continuous x).const_mul _

theorem transition_mono : Monotone transition := by
  intro a b h
  rcases h.eq_or_lt with he|hl
  · rw [he]
  obtain ⟨u,_,he⟩ := Rounding.variation transition_deriv hl
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr mass_pos.le) (density_nonneg u))
    (sub_nonneg.mpr h)

theorem transition_zero : transition 0 = 0 := by simp [transition]

theorem transition_one : transition 1 = 1 := by
  exact inv_mul_cancel₀ mass_pos.ne'

theorem transition_left {x : ℝ} (hx : x ≤ 0) : transition x = 0 := by
  rcases hx.eq_or_lt with rfl|h
  · exact transition_zero
  obtain ⟨u,hu,he⟩ := Rounding.variation transition_deriv h
  rw [transition_zero,density_zero (.inl hu.2.le)] at he
  linarith

theorem transition_right {x : ℝ} (hx : 1 ≤ x) : transition x = 1 := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,transition_one]
  obtain ⟨u,hu,he⟩ := Rounding.variation transition_deriv h
  rw [transition_one,density_zero (.inr hu.1.le)] at he
  linarith

theorem transition_range (x : ℝ) : 0 ≤ transition x ∧ transition x ≤ 1 := by
  constructor
  · rcases le_total x 0 with h|h
    · exact (transition_left h).ge
    · exact transition_zero.ge.trans (transition_mono h)
  · rcases le_total 1 x with h|h
    · exact (transition_right h).le
    · exact (transition_mono h).trans transition_one.le

theorem transition_all : AllOrders transition := by
  refine ⟨transition_smooth,?_⟩
  intro s hs
  obtain ⟨C,hC,hb⟩ := density_all.order s hs
  let D := max C mass⁻¹
  have hc : C ≤ D := le_max_left _ _
  have hd := hC.trans hc
  have hm : mass⁻¹ ≤ D := le_max_right _ _
  have hp := mass_pos
  refine ⟨D,hd,?_⟩
  intro j x
  cases j with
  | zero =>
    simpa [weight,Real.norm_eq_abs,abs_of_nonneg (transition_range x).1] using
      (transition_range x).2.trans hd
  | succ j =>
    have he : deriv transition = fun u => mass⁻¹*density u :=
      funext fun u => (transition_deriv u).deriv
    rw [iteratedDeriv_succ',he,iteratedDeriv_const_mul_field,norm_mul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    have ht := (hb j x).trans (weight_mono (zero_le_one.trans hC) hc le_rfl j)
    refine le_trans (mul_le_mul hm ht (norm_nonneg _) (zero_le_one.trans hd)) ?_
    have hf : (j.factorial:ℝ) ≤ ((j+1).factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ j)
    rw [weight,weight,← mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hf (by linarith))
      (pow_nonneg (zero_le_one.trans hd) _)

theorem AllOrders.affine {f : ℝ → ℝ} (h : AllOrders f) (a b : ℝ) :
    AllOrders (fun x => f (a*x+b)) := by
  refine ⟨h.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const),?_⟩
  intro s hs
  obtain ⟨C,hC,hb⟩ := h.order s hs
  have hp : 0 < C := zero_lt_one.trans_le hC
  have hm : 1 ≤ max 1 |a| := le_max_left _ _
  refine ⟨max 1 |a| * C,one_le_mul_of_one_le_of_one_le hm hC,?_⟩
  intro j x
  have hh : ContDiff ℝ ∞ (fun z => f (z+b)) := h.smooth.comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_comp_const_mul (show ContDiff ℝ j (fun z => f (z+b)) from
    hh.of_le (by simp)) a,iteratedDeriv_comp_add_const,norm_mul,norm_pow,Real.norm_eq_abs]
  have ha : |a|^j ≤ max 1 |a|^(j+1) :=
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ hm (by omega))
  exact (mul_le_mul ha (hb j (a*x+b)) (norm_nonneg _) (by positivity)).trans_eq
    (by unfold weight; rw [mul_pow,mul_assoc])

/-- The transition plateaus contain a neighborhood of the closed body.
The support stays strictly inside the enlarged beam. -/
def cutoff (x : ℝ) := transition (8*x+3/2) * transition (-8*x+19/2)

theorem cutoff_all : AllOrders cutoff :=
  (transition_all.affine 8 (3/2)).mul (transition_all.affine (-8) (19/2))

theorem cutoff_one {x : ℝ} (hl : -(1:ℝ)/16 ≤ x) (hu : x ≤ 17/16) :
    cutoff x = 1 := by
  rw [cutoff,transition_right (by linarith : 1 ≤ 8*x+3/2),
    transition_right (by linarith : 1 ≤ -8*x+19/2),mul_one]

theorem cutoff_zero {x : ℝ} (h : x ≤ -(3:ℝ)/16 ∨ 19/16 ≤ x) :
    cutoff x = 0 := by
  rcases h with h|h
  · rw [cutoff,transition_left (by linarith : 8*x+3/2 ≤ 0),zero_mul]
  · rw [cutoff,transition_left (by linarith : -8*x+19/2 ≤ 0),mul_zero]

end Billiards.Optics.Gevrey
