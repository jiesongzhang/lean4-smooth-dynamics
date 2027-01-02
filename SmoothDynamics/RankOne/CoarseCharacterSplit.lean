/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseCharacterProjection
public import SmoothDynamics.RankOne.CoarseCharacterRestriction
public import SmoothDynamics.RankOne.CoarseJordanDetect
public import SmoothDynamics.RankOne.CoarseJordanRadius

/-!
# The real stable and unstable projections of a hyperbolic element

Cut the ordinary joint eigenrows at modulus one. The restricted
representations on the two real images contract in opposite time
directions, even in the presence of nilpotent parts.
-/

@[expose] public section

open Filter Function Set Multiplicative Topology

namespace SmoothDynamics.RankOne.Coarse

variable {k : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] {A : Multiplicative (Fin k → ℤ) →* (U ≃L[ℝ] U)}
    {a : Fin k → ℤ}

/-- The lifted row is fixed by the projection on the full space. -/
theorem CentralProjection.lift_row {P : Module.End ℝ U} (h : CentralProjection A P) {χ}
    (hχ : χ ∈ charactersIn (rowAction h.restrictAction) ⊤) :
    ∃ f : U →L[ℝ] ℂ, f ≠ 0 ∧ Eigenrow A χ f ∧ ∀ x, f (P x) = f x := by
  obtain ⟨l, _, hl, he⟩ := hχ
  let f := l.comp P.rangeRestrict.toContinuousLinearMap
  refine ⟨f, ?_, ?_, ?_⟩
  · intro hz
    apply hl
    refine ContinuousLinearMap.ext fun x ↦ ?_
    obtain ⟨u, rfl⟩ := P.surjective_rangeRestrict x
    exact congrArg (fun v : U →L[ℝ] ℂ ↦ v u) hz
  · intro g x
    change l (P.rangeRestrict (A g x)) = χ g * l (P.rangeRestrict x)
    rw [h.restrictAction_projection g x]
    exact eigenrow_iff.mpr he g _
  · intro x
    apply congrArg l
    exact Subtype.ext (LinearMap.congr_fun h.idem.eq x)

/-- Unit eigenvalues on the real model can be tested by complex rows. -/
theorem row_hyperbolic (ha : ModelHyperbolic (realAction A (ofAdd a)))
    {χ} (hχ : χ ∈ charactersIn (rowAction A) ⊤) : ‖χ (ofAdd a)‖ ≠ 1 := by
  obtain ⟨f, _, hf, he⟩ := hχ
  have hn : f.toLinearMap ≠ 0 := fun h ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h))
  refine ha _ (eigenvalue_of_covector _ hn ?_)
  exact LinearMap.ext (eigenrow_iff.mpr he (ofAdd a))

/-- A simultaneous real splitting into the contracting and expanding
parts of a single hyperbolic model element. -/
theorem exists_stable_projection (ha : ModelHyperbolic (realAction A (ofAdd a))) :
    ∃ (P : Module.End ℝ U) (hp : CentralProjection A P),
      gelfandRadius (hp.restrictAction (ofAdd a)).toContinuousLinearMap < 1 ∧
      gelfandRadius (hp.compl.restrictAction (ofAdd (-a))).toContinuousLinearMap < 1 := by
  let : FiniteDimensional ℂ (U →L[ℝ] ℂ) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let W := charactersIn (rowAction A) ⊤
  let S := {χ ∈ W | ‖χ (ofAdd a)‖ < 1}
  let T := {χ ∈ W | 1 < ‖χ (ofAdd a)‖}
  have hf : W.Finite := charactersIn_finite _ _
  have hcut : SeparatesRows A S T := by
    apply SeparatesRows.of_moduli
    · apply hf.subset
      exact fun _ h ↦ h.1
    · apply hf.subset
      exact fun _ h ↦ h.1
    intro χ hχ ψ hψ
    exact ⟨ofAdd a, (hχ.2.trans hψ.2).ne'⟩
  obtain ⟨P, hp, hs, ht⟩ := hcut
  refine ⟨P, hp, (radius_lt_one_iff_rows _ _).mpr ?_, (radius_lt_one_iff_rows _ _).mpr ?_⟩
  · intro χ hχ
    obtain ⟨f, hf₀, he, hfix⟩ := hp.lift_row hχ
    rw [← Real.exp_lt_one_iff, exp_characterWeight]
    by_contra! h
    have hT : χ ∈ T := ⟨he.character hf₀,
      lt_of_le_of_ne h (row_hyperbolic ha (he.character hf₀)).symm⟩
    exact hf₀ (ContinuousLinearMap.ext fun z ↦ (hfix z).symm.trans (ht χ hT f he z))
  · intro χ hχ
    obtain ⟨f, hf₀, he, hfix⟩ := hp.compl.lift_row hχ
    rw [latticePoint_neg, map_neg, neg_lt_zero, ← Real.one_lt_exp_iff, exp_characterWeight]
    by_contra! h
    have hS : χ ∈ S := ⟨he.character hf₀,
      lt_of_le_of_ne h (row_hyperbolic ha (he.character hf₀))⟩
    apply hf₀
    refine ContinuousLinearMap.ext fun z ↦ (hfix z).symm.trans ?_
    rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, hs χ hS f he, sub_self, zero_apply]

end SmoothDynamics.RankOne.Coarse
