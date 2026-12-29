import TheoremBBridge.FamilyTorus
import TheoremBBridge.FamilyDense

/-!
# A convergent past lies on the expanding line

Lift the two circle coordinates of a past converging to zero using
representatives of smallest absolute value. Eventually the integer matrix
relates consecutive lifts exactly. Their signed area with the expanding
eigenvector grows in absolute value under the inverse map, so convergence
forces this area to vanish.
-/

open Set Filter Topology Real
open InvariantGraphs.ExampleCat

namespace LedrappierYoung.Fourier
noncomputable section

/-- Absolute area along one inverse step, for either sign of the determinant. -/
theorem abs_wedge_step (d : Data) {a b x y : ℝ}
    (h₁ : (d.A.val 0 0 : ℝ) * a + (d.A.val 0 1 : ℝ) * b = x)
    (h₂ : (d.A.val 1 0 : ℝ) * a + (d.A.val 1 1 : ℝ) * b = y) :
    |d.v 0 * b - d.v 1 * a| = d.l * |d.v 0 * y - d.v 1 * x| := by
  have hd : |(d.A.val.det : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp d.A.isUnit) with h | h <;>
      norm_num [h]
  have he : d.l * (d.v 0 * y - d.v 1 * x) =
      (d.A.val.det : ℝ) * (d.v 0 * b - d.v 1 * a) := by
    rw [mul_sub,← mul_assoc d.l,← mul_assoc d.l,← d.eigen 0,← d.eigen 1,← h₁,← h₂,
      Matrix.det_fin_two,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    ring
  have hh := congrArg abs he
  rw [abs_mul,abs_of_pos (zero_lt_one.trans d.expanding),abs_mul,hd,one_mul] at hh
  exact hh.symm

private theorem short_representative (z : UnitAddCircle) :
    ∃ u : ℝ, (u : UnitAddCircle) = z ∧ |u| = ‖z‖ := by
  obtain ⟨w,hw⟩ := QuotientAddGroup.mk_surjective z
  change (w : UnitAddCircle) = z at hw
  have hz : (((round w : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round w,by rw [zsmul_eq_mul,mul_one]⟩
  exact ⟨w - round w,by rw [AddCircle.coe_sub,hz,sub_zero,hw],
    by rw [← hw,UnitAddCircle.norm_eq]⟩

private theorem lift_row {a b c : ℕ → ℝ} (p q : ℤ)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0))
    (he : ∀ n, p • (a (n+1) : UnitAddCircle) + q • (b (n+1) : UnitAddCircle) =
      (c n : UnitAddCircle)) :
    ∀ᶠ n : ℕ in atTop, (p : ℝ) * a (n+1) + (q : ℝ) * b (n+1) = c n := by
  let u (n : ℕ) := (p : ℝ) * a (n+1) + (q : ℝ) * b (n+1)
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,add_zero,u] using
      ((ha.comp (tendsto_add_atTop_nat 1)).const_mul (p:ℝ)).add
        ((hb.comp (tendsto_add_atTop_nat 1)).const_mul (q:ℝ))
  have hh : Tendsto (fun n => |u n - c n|) atTop (𝓝 0) := by simpa using (hu.sub hc).abs
  filter_upwards [hh.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  have he' : (u n : UnitAddCircle) = (c n : UnitAddCircle) := by
    unfold u
    rw [← zsmul_eq_mul,← zsmul_eq_mul,AddCircle.coe_add,AddCircle.coe_zsmul,
      AddCircle.coe_zsmul,he]
  have h := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero (x := u n - c n)).mpr
    (by rw [abs_one]; exact hn)
  rw [AddCircle.coe_sub,he',sub_self,norm_zero,eq_comm,abs_eq_zero,sub_eq_zero] at h
  exact h

/-- Any backward orbit tending to the origin eventually has a representative
on the expanding eigenspace. -/
theorem lift_on_line (d : Data) {z : ℕ → X}
    (ht : ∀ n, base d.A (z (n+1)) = z n)
    (hlim : Tendsto (fun n => ‖z n‖) atTop (𝓝 0)) :
    ∃ (n : ℕ) (t : ℝ), orbit d.v t 0 = z n := by
  choose a ha hna using fun n => short_representative (z n).1
  choose b hb hnb using fun n => short_representative (z n).2
  have h₀ : Tendsto a atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => by rw [Function.comp_apply,hna]; exact le_max_left _ _) hlim
  have h₁ : Tendsto b atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => by rw [Function.comp_apply,hnb]; exact le_max_right _ _) hlim
  have hfst := lift_row (d.A.val 0 0) (d.A.val 0 1) h₀ h₁ h₀
    (fun n => by rw [ha,hb,ha]; exact congrArg Prod.fst (ht n))
  have hsnd := lift_row (d.A.val 1 0) (d.A.val 1 1) h₀ h₁ h₁
    (fun n => by rw [ha,hb,hb]; exact congrArg Prod.snd (ht n))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hfst.and hsnd)
  let w (n : ℕ) := |d.v 0 * b n - d.v 1 * a n|
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero,abs_zero,w] using
      ((h₁.const_mul (d.v 0)).sub (h₀.const_mul (d.v 1))).abs
  have hmono (n : ℕ) (hn : N ≤ n) : w N ≤ w n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have he : w (n+1) = d.l * w n := abs_wedge_step d (hN n hn).1 (hN n hn).2
      rw [he]
      exact ih.trans (le_mul_of_one_le_left (abs_nonneg _) d.expanding.le)
  have hwN : w N ≤ 0 := ge_of_tendsto hw ((eventually_ge_atTop N).mono hmono)
  have he := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hwN (abs_nonneg _)))
  have hy : d.v 1 * (a N / d.v 0) = b N := by
    rw [← mul_div_assoc,div_eq_iff d.fst_ne_zero,← he,mul_comm]
  refine ⟨N,a N / d.v 0,?_⟩
  simp [orbit,mul_div_cancel₀ _ d.fst_ne_zero,hy,ha,hb]

end
end LedrappierYoung.Fourier
