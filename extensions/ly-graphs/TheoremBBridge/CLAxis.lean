import TheoremBBridge.CUProduct

/-!
# The primitive center period in a normalized eigenbasis

The period frame can have arbitrary lengths and angles. In the eigenbasis
the period of the normalized center coordinate is precisely the physical
length of the middle period vector.
-/

namespace LedrappierYoung.StrongArc.Cone

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : Type} [AddCommGroup M]

namespace Center

def projection (π : W →+ M) (b : Coeff ≃L[ℝ] W) : Coeff →+ M :=
  π.comp b.toLinearEquiv.toAddEquiv.toAddMonoidHom

theorem projection_apply (π : W →+ M) (b : Coeff ≃L[ℝ] W) (v : Coeff) :
    projection π b v = π (b v) := rfl

/-- Period and exact separation for the middle coordinate. -/
structure Axis (π : Coeff →+ M) (a : ℝ) : Prop where
  pos : 0 < a
  period : π (Pi.single 1 a) = 0
  separation : ∀ v, π v = 0 → ∃ k : ℤ, v 1 = k • a

end Center

namespace HyperbolicBlock

open Center

variable (T : HyperbolicBlock)

theorem eigen_center (s u : ℝ) (hne : s ≠ u) :
    T.eigenFrame s u hne (Pi.single 1 1) = Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp [eigenFrame_apply,eigenMap_apply]

theorem eigen_axis (e : Coeff ≃L[ℝ] W) (π : W →+ M)
    (hπ : ∀ v : Coeff, π (e v) = 0 ↔ ∀ i, ∃ k : ℤ, v i = k)
    (s u : ℝ) (hne : s ≠ u) :
    let b := (T.eigenFrame s u hne).trans e
    Axis (projection π ((scale b).trans b)) ‖column e 1‖ := by
  let b := (T.eigenFrame s u hne).trans e
  have he : column b 1 = column e 1 := congrArg e (T.eigen_center s u hne)
  have ha := column_pos e 1
  refine ⟨ha,?_,?_⟩
  · have hb : scale b (Pi.single 1 ‖column e 1‖) = Pi.single 1 1 := by
      ext i
      change ‖column b i‖⁻¹ * (Pi.single 1 ‖column e 1‖ : Coeff) i = _
      by_cases hi : i = 1
      · subst i
        rw [he,Pi.single_eq_same,Pi.single_eq_same,inv_mul_cancel₀ ha.ne']
      simp [Pi.single_eq_of_ne hi]
    change π (b (scale b (Pi.single 1 ‖column e 1‖))) = 0
    rw [hb,show b (Pi.single 1 1) = e (Pi.single 1 1) from he]
    refine (hπ _).mpr ?_
    intro i
    by_cases hi : i = 1
    · exact ⟨1,by simp [hi]⟩
    exact ⟨0,by simp [Pi.single_eq_of_ne hi]⟩
  intro v hv
  have h := (hπ (T.eigenFrame s u hne (scale b v))).mp hv 1
  obtain ⟨k,hk⟩ := h
  change ‖column b 1‖⁻¹ * v 1 = (k : ℝ) at hk
  rw [he,← div_eq_inv_mul] at hk
  exact ⟨k,by rw [zsmul_eq_mul]; exact (div_eq_iff ha.ne').mp hk⟩

theorem model_with_axis (e : Coeff ≃L[ℝ] W) (π : W →+ M)
    (hπ : ∀ v : Coeff, π (e v) = 0 ↔ ∀ i, ∃ k : ℤ, v i = k) :
    (∀ w, π w = 0 ↔ π (T.model e w) = 0) ∧
    ∃ (b : Coeff ≃L[ℝ] W) (r : Fin 3 → ℝ),
      (∀ i, T.model e (column b i) = r i • column b i) ∧
      (∀ i, ‖column b i‖ = 1) ∧ |r 0| < 1 ∧ r 1 = 1 ∧ 1 < |r 2| ∧
      column b 1 = ‖column e 1‖⁻¹ • column e 1 ∧
      Axis (projection π b) ‖column e 1‖ := by
  obtain ⟨s,u,hs,hu,he,hf⟩ := T.roots
  have hne : s ≠ u := fun h => (hs.trans hu).ne (congrArg abs h)
  let B := T.eigenFrame s u hne
  let b := B.trans e
  have h (i : Fin 3) : T.model e (column b i) = triple s 1 u i • column b i := by
    change T.model e (e (column B i)) = triple s 1 u i • e (column B i)
    rw [model_apply,T.eigen_columns s u hne he hf,map_smul]
  have h₁ : column b 1 = column e 1 := congrArg e (T.eigen_center s u hne)
  exact ⟨T.kernel e π hπ,(scale b).trans b,triple s 1 u,normalize _ _ _ h,
    scaled_unit b,hs,rfl,hu,by rw [scaled_column,h₁],T.eigen_axis e π hπ s u hne⟩

end HyperbolicBlock
end
end LedrappierYoung.StrongArc.Cone
