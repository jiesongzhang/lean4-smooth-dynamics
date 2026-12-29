import TheoremBBridge.SlopeWindowWinner

/-!
# Scalar cone estimates for diagonal actions

The model basis need not be orthogonal. The norm in the coefficient
space below is the maximum of the three absolute coordinates.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone

variable {X : Type} {f : X ≃ X} {r : Fin 3 → ℝ} {δ γ : ℝ}

abbrev Coeff := Fin 3 → ℝ

/-- A separated diagonal model and an error bound on its rows. -/
structure Narrow (D : X → Coeff →L[ℝ] Coeff) (r : Fin 3 → ℝ) (δ γ : ℝ) : Prop where
  pos : 0 < γ
  error : 0 < δ
  small : 3 * δ < γ
  gap : ∀ i j, i < j → |r i| + γ ≤ |r j|
  rows : ∀ x v i, |D x v i - r i * v i| ≤ δ * ‖v‖

/-- A projective graph expressed in the affine chart of a dominant coordinate. -/
structure Line [TopologicalSpace X] (f : X ≃ X) (D : X → Coeff →L[ℝ] Coeff)
    (j : Fin 3) (p : X → Coeff) : Prop where
  cont : Continuous p
  norm : ∀ x, ‖p x‖ = 1
  axis : ∀ x, p x j = 1
  eq : ∀ x, D x (p x) = D x (p x) j • p (f x)

theorem coeff_le (v : Coeff) (i : Fin 3) : |v i| ≤ ‖v‖ :=
  (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v i)

theorem max_eq (v : Coeff) {j : Fin 3} (h : ∀ i, |v i| ≤ |v j|) : ‖v‖ = |v j| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i =>
    (Real.norm_eq_abs _).trans_le (h i)) (coeff_le _ _)

theorem abs_delta {a b K : ℝ} (h : |a - b| ≤ K) : abs (|a| - |b|) ≤ K := by
  simpa only [Real.norm_eq_abs] using (abs_norm_sub_norm_le a b).trans
    ((Real.norm_eq_abs _).trans_le h)

variable {D : X → Coeff →L[ℝ] Coeff} {i j : Fin 3} {p q : X → Coeff}

theorem Narrow.strict (H : Narrow D r δ γ) (x : X) {v : Coeff} (hv : v ≠ 0)
    (h : ∀ i, |v i| ≤ |v j|) (hi : i < j) : |D x v i| < |D x v j| := by
  have hu := (abs_le.mp (abs_delta (H.rows x v i))).2
  have hl := (abs_le.mp (abs_delta (H.rows x v j))).1
  rw [abs_mul] at hu hl
  rw [← max_eq v h] at hl
  have hg : |r i| + 2 * δ < |r j| := by linarith [H.gap i j hi,H.error,H.small]
  nlinarith only [hu,hl,mul_lt_mul_of_pos_right hg (norm_pos_iff.mpr hv),
    mul_le_mul_of_nonneg_left (coeff_le v i) (abs_nonneg (r i))]

variable [TopologicalSpace X] [CompactSpace X]

/-- Along a compact orbit family the larger of two expansion factors
can be tested at the maximum, by moving back one step if needed. -/
theorem Narrow.max_bound (H : Narrow D r δ γ) (hij : i ≠ j)
    {u : X → ℝ} (hc : Continuous u) {B : ℝ}
    (he : ∀ x, |r j * u (f x) - r i * u x| ≤ B) (x : X) : γ * |u x| ≤ B := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ _⟩ hc.abs.continuousOn
  have hle (z : X) : |u z| ≤ |u y| := hy (mem_univ z)
  refine (mul_le_mul_of_nonneg_left (hle x) H.pos.le).trans ?_
  rcases lt_or_gt_of_ne hij with hl | hl
  · have hh := (abs_le.mp (abs_delta (he (f.symm y)))).2
    rw [f.apply_symm_apply, abs_mul, abs_mul] at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_right (H.gap i j hl) (abs_nonneg (u y)),
      mul_le_mul_of_nonneg_left (hle (f.symm y)) (abs_nonneg (r i))]
  have hh := (abs_le.mp (abs_delta (he y))).1
  rw [abs_mul, abs_mul] at hh
  nlinarith only [hh, mul_le_mul_of_nonneg_right (H.gap j i hl) (abs_nonneg (u y)),
    mul_le_mul_of_nonneg_left (hle (f y)) (abs_nonneg (r j))]

end LedrappierYoung.StrongArc.Cone
