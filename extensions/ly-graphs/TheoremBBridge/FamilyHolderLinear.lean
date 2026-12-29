import TheoremBBridge.FamilyDense

/-!
# Uniform growth of all lifted displacements

For the two-dimensional integral matrix the other root is the
determinant divided by the expanding eigenvalue. Its sign is arbitrary.
The two spectral projections need not be orthogonal. Their operator
norms control every iterate in the maximum norm by a constant times
the expanding eigenvalue to the power of the iterate.
-/

namespace LedrappierYoung.Fourier

noncomputable section

/-- The real linear action of the integral matrix on the cover. -/
def onCover (A : ToralGL) : Vec →L[ℝ] Vec where
  toFun v i := (A.val i 0 : ℝ) * v 0 + (A.val i 1 : ℝ) * v 1
  map_add' v w := by ext i; simp only [Pi.add_apply]; ring
  map_smul' t v := by ext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
  cont := by fun_prop

theorem onCover_apply (A : ToralGL) (v : Vec) (i : Fin 2) :
    onCover A v i = (A.val i 0 : ℝ) * v 0 + (A.val i 1 : ℝ) * v 1 := rfl

private theorem onCover_quad (A : ToralGL) (v : Vec) :
    onCover A (onCover A v) =
      ((A.val 0 0 : ℝ) + A.val 1 1) • onCover A v - (A.val.det : ℝ) • v := by
  ext i
  fin_cases i <;> simp [onCover_apply, Matrix.det_fin_two] <;> ring

/-- The second eigenvalue may be negative for an orientation reversing matrix. -/
def secondRoot (d : Data) : ℝ := (d.A.val.det : ℝ) / d.l

theorem abs_secondRoot_lt_one (d : Data) : |secondRoot d| < 1 := by
  have hp := zero_lt_one.trans d.expanding
  have hdet : |(d.A.val.det : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp d.A.isUnit) with h|h <;>
      simp [h]
  rw [secondRoot, abs_div, hdet, abs_of_pos hp]
  exact (div_lt_one hp).mpr d.expanding

theorem secondRoot_quad (d : Data) (v : Vec) :
    onCover d.A (onCover d.A v) =
      (d.l + secondRoot d) • onCover d.A v - (d.l * secondRoot d) • v := by
  have hp := zero_lt_one.trans d.expanding
  have hdet : d.l * secondRoot d = (d.A.val.det : ℝ) := mul_div_cancel₀ _ hp.ne'
  have he : onCover d.A d.v = d.l • d.v := funext d.eigen
  have hv := onCover_quad d.A d.v
  rw [he,map_smul,he,← hdet] at hv
  have hv' := congrFun hv 0
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hv'
  have ht : (d.A.val 0 0 : ℝ) + d.A.val 1 1 = d.l + secondRoot d := by
    apply mul_right_cancel₀ (mul_ne_zero hp.ne' d.fst_ne_zero)
    linarith only [hv']
  rw [onCover_quad,hdet,ht]

/-- An explicit operator bound for all nonnegative iterates in terms of
the spectral radius, including directions off the expanding eigenline. -/
theorem onCover_growth (d : Data) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (v : Vec),
      ‖(onCover d.A)^[n] v‖ ≤ B * (d.l ^ n * ‖v‖) := by
  let L := onCover d.A
  let m := secondRoot d
  have hm : |m| < d.l := (abs_secondRoot_lt_one d).trans d.expanding
  have hml : m < d.l := (le_abs_self m).trans_lt hm
  have hne := (sub_pos.mpr hml).ne'
  let P := (d.l - m)⁻¹ • (L - m • ContinuousLinearMap.id ℝ Vec)
  let Q := ContinuousLinearMap.id ℝ Vec - P
  have hP (v : Vec) : P v = (d.l - m)⁻¹ • (L v - m • v) := rfl
  have hQ (v : Vec) : Q v = v - P v := rfl
  have h₁ (v : Vec) : L (P v) = d.l • P v := by
    have h : L (L v) = (d.l + m) • L v - (d.l * m) • v := secondRoot_quad d v
    rw [hP, map_smul, map_sub, map_smul, h]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h₂ (v : Vec) : L (Q v) = m • Q v := by
    have he : (d.l - m) • P v = L v - m • v := by
      rw [hP,smul_inv_smul₀ hne]
    rw [sub_smul] at he
    rw [hQ,map_sub,h₁,smul_sub]
    rw [sub_eq_iff_eq_add.mp he.symm]
    abel
  have hiter (n : ℕ) (v : Vec) :
      L^[n] v = d.l ^ n • P v + m ^ n • Q v := by
    induction n with
    | zero => simp [hQ]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_add, map_smul, map_smul, h₁, h₂,
        pow_succ,pow_succ,mul_smul,mul_smul]
  have hp := zero_lt_one.trans d.expanding
  refine ⟨1 + (‖P‖ + ‖Q‖),by positivity,fun n v => ?_⟩
  change ‖L^[n] v‖ ≤ _
  rw [hiter]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow,abs_pow,abs_of_pos hp]
  have h₃ := mul_le_mul_of_nonneg_left (P.le_opNorm v) (pow_pos hp n).le
  have h₄ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg m) hm.le n)
    (Q.le_opNorm v) (norm_nonneg _) (pow_pos hp n).le
  exact (add_le_add h₃ h₄).trans (by linarith only [mul_nonneg (pow_pos hp n).le (norm_nonneg v)])

end
end LedrappierYoung.Fourier
