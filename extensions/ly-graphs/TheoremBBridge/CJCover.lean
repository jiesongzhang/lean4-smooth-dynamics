import TheoremBBridge.CJColumns
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Lifting the parameter changes

Only the differential of the forward map is needed. The equality for
the reversed parameter follows by differentiating the inverse identity.
-/

open Filter Set
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc.Cone.CenterJet

noncomputable section

variable {X : Type} [MetricSpace X] {f : X ≃ X} {r : Fin 3 → ℝ}
    {p : X → Coeff} {D : X → Coeff →L[ℝ] Coeff}
    {π : Coeff → X} {F : Coeff ≃ₜ Coeff} {δ γ : ℝ}
    {s z : X → ℝ}

structure Cover (π : Coeff → X) (F : Coeff ≃ₜ Coeff) (f : X ≃ X)
    (D : X → Coeff →L[ℝ] Coeff) : Prop where
  proj : Continuous π
  base : Continuous f
  base_inv : Continuous f.symm
  direct : Differentiable ℝ F
  inverse : Differentiable ℝ F.symm
  intertwine : ∀ x, π (F x) = f (π x)
  derivative : ∀ x, fderiv ℝ F x = D (π x)

namespace Cover

variable (C : Cover π F f D) (P : Line f D 1 p)

include C in
theorem back (x) : π (F.symm x) = f.symm (π x) := by
  apply f.injective
  rw [← C.intertwine,F.apply_symm_apply,f.apply_symm_apply]

include C P

theorem forward (h : Along π p s z) :
    Along π p (fun x => s (f x)) (fun x => D x (p x) 1 * z (f x)) := by
  intro g t a hg
  have h₁ := ((C.direct (g t)).hasFDerivAt.comp_hasDerivAt t hg)
  rw [C.derivative,map_smul,P.eq,smul_smul,← C.intertwine] at h₁
  have he := h _ _ _ h₁
  simpa only [Function.comp_apply,C.intertwine,smul_eq_mul,mul_assoc] using he

theorem back_field (hn : ∀ x, D x (p x) 1 ≠ 0) (x : Coeff) :
    fderiv ℝ F.symm x (p (π x)) =
      (D (π (F.symm x)) (p (π (F.symm x))) 1)⁻¹ • p (π (F.symm x)) := by
  obtain ⟨y,rfl⟩ := F.surjective x
  rw [F.symm_apply_apply,C.intertwine]
  have he := (C.inverse (F y)).hasFDerivAt.comp y (C.direct y).hasFDerivAt
  have hi : (⇑F.symm ∘ ⇑F) = id := funext F.symm_apply_apply
  rw [hi,C.derivative] at he
  have hu : (fderiv ℝ F.symm (F y)).comp (D (π y)) = ContinuousLinearMap.id ℝ Coeff :=
    he.unique (hasFDerivAt_id _)
  have hv := DFunLike.congr_fun hu (p (π y))
  rw [ContinuousLinearMap.comp_apply,P.eq,map_smul,ContinuousLinearMap.id_apply] at hv
  exact (eq_inv_smul_iff₀ (hn _)).mpr hv

theorem backward (hn : ∀ x, D x (p x) 1 ≠ 0) (h : Along π p s z) :
    Along π p (fun x => s (f.symm x))
      (fun x => z (f.symm x) / D (f.symm x) (p (f.symm x)) 1) := by
  intro g t a hg
  have h₁ := ((C.inverse (g t)).hasFDerivAt.comp_hasDerivAt t hg)
  rw [map_smul,C.back_field P hn,smul_smul] at h₁
  have he := h _ _ _ h₁
  simpa only [Function.comp_apply,C.back,smul_eq_mul,mul_assoc,div_eq_mul_inv,
    mul_comm (D _ _ 1)⁻¹] using he

variable [CompactSpace X]

theorem regular (h : Narrow D r δ γ) (hc : r 1 = 1) (hδ : 5*δ < γ)
    (H : Columns π p D) :
    ∃ j : X → Coeff, Continuous j ∧ ∀ g : ℝ → Coeff,
      (∀ t, HasDerivAt g (p (π (g t))) t) →
      ContDiff ℝ 2 g ∧ ∀ t, HasDerivAt (fun s => p (π (g s))) (j (π (g t))) t := by
  obtain ⟨_,W⟩ := window h P hc hδ
  obtain ⟨J,hJ,hA⟩ := H.variation
  have hm : Continuous (fun x => D x (p x) 1) :=
    (continuous_apply _).comp (H.continuous.comp (continuous_id.prodMk P.cont))
  exact CenterJet.regular C.proj P h hc hδ
    (J := J) ⟨C.base,C.base_inv,H.continuous,hJ,hm,W.nz⟩
    ⟨fun h => C.forward P h,fun h => C.backward P W.nz h,hA⟩

end Cover
end
end LedrappierYoung.StrongArc.Cone.CenterJet
