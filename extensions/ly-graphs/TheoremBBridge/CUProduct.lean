import TheoremBBridge.CUEigen

/-!
# A concrete source of all algebraic data for the perturbation theorem

Given the periods and a hyperbolic integral two-by-two block, the map
on the cover is specified by the block itself. The unit eigenbasis and
signed rates are obtained in the proof. The period frame need not be
isometric or orthogonal.
-/

namespace LedrappierYoung.StrongArc.Cone.HyperbolicBlock

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem column_pos (e : Coeff ≃L[ℝ] W) (i : Fin 3) : 0 < ‖column e i‖ := by
  apply norm_pos_iff.mpr
  intro h
  have he : (Pi.single i 1 : Coeff) = 0 := e.injective (h.trans (map_zero e).symm)
  have hh := congrFun he i
  simp at hh

/-- Normalize each column separately, in the physical norm. -/
def scale (e : Coeff ≃L[ℝ] W) : Coeff ≃L[ℝ] Coeff :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v i => ‖column e i‖⁻¹ * v i
      invFun := fun v i => ‖column e i‖ * v i
      left_inv := fun v => by
        ext i
        exact mul_inv_cancel_left₀ (column_pos e i).ne' _
      right_inv := fun v => by
        ext i
        exact inv_mul_cancel_left₀ (column_pos e i).ne' _
      map_add' := fun v w => by
        ext i
        exact mul_add _ _ _
      map_smul' := fun t v => by
        ext i
        exact mul_left_comm _ _ _ }

theorem scale_axis (e : Coeff ≃L[ℝ] W) (i : Fin 3) :
    scale e (Pi.single i 1) = ‖column e i‖⁻¹ • (Pi.single i 1 : Coeff) := by
  ext j
  change ‖column e j‖⁻¹ * (Pi.single i 1 : Coeff) j =
    ‖column e i‖⁻¹ * (Pi.single i 1 : Coeff) j
  by_cases h : j = i
  · rw [h]
  simp [Pi.single_eq_of_ne h]

theorem scaled_column (e : Coeff ≃L[ℝ] W) (i : Fin 3) :
    column ((scale e).trans e) i = ‖column e i‖⁻¹ • column e i := by
  change e (scale e (Pi.single i 1)) = _
  rw [scale_axis,map_smul]
  rfl

theorem scaled_unit (e : Coeff ≃L[ℝ] W) (i : Fin 3) :
    ‖column ((scale e).trans e) i‖ = 1 := by
  rw [scaled_column,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (column_pos e i).ne']

theorem normalize (A : W ≃L[ℝ] W) (e : Coeff ≃L[ℝ] W) (r : Fin 3 → ℝ)
    (h : ∀ i, A (column e i) = r i • column e i) (i : Fin 3) :
    A (column ((scale e).trans e) i) = r i • column ((scale e).trans e) i := by
  rw [scaled_column,map_smul,h,smul_comm]

variable (M : HyperbolicBlock)

/-- Inputs for the linear map in the perturbation theorem, with no
spectral or normalization hypotheses on the chosen periods. -/
theorem eigendata (e : Coeff ≃L[ℝ] W) :
    ∃ (b : Coeff ≃L[ℝ] W) (r : Fin 3 → ℝ),
      (∀ i, M.model e (column b i) = r i • column b i) ∧
      (∀ i, ‖column b i‖ = 1) ∧ |r 0| < 1 ∧ r 1 = 1 ∧ 1 < |r 2| := by
  obtain ⟨s,u,hs,hu,he,hf⟩ := M.roots
  have hne : s ≠ u := fun h => ((hs.trans hu).ne (congrArg abs h))
  let T := M.eigenFrame s u hne
  let b := T.trans e
  have h (i : Fin 3) : M.model e (column b i) = triple s 1 u i • column b i := by
    change M.model e (e (column T i)) = triple s 1 u i • e (column T i)
    rw [model_apply,M.eigen_columns s u hne he hf,map_smul]
  exact ⟨(scale b).trans b,triple s 1 u,normalize _ _ _ h,scaled_unit b,hs,rfl,hu⟩

/-- All algebraic hypotheses, including the two directions of preservation
of the period group, follow from the integer block and the period frame. -/
theorem model_data {X : Type} [Zero X] (e : Coeff ≃L[ℝ] W) (π : W → X)
    (hπ : ∀ v : Coeff, π (e v) = 0 ↔ ∀ i, ∃ k : ℤ, v i = k) :
    (∀ w, π w = 0 ↔ π (M.model e w) = 0) ∧
    ∃ (b : Coeff ≃L[ℝ] W) (r : Fin 3 → ℝ),
      (∀ i, M.model e (column b i) = r i • column b i) ∧
      (∀ i, ‖column b i‖ = 1) ∧ |r 0| < 1 ∧ r 1 = 1 ∧ 1 < |r 2| :=
  ⟨M.kernel e π hπ,M.eigendata e⟩

end
end LedrappierYoung.StrongArc.Cone.HyperbolicBlock
