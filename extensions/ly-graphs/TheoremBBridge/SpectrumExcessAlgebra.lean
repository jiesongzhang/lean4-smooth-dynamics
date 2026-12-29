import TheoremBBridge.Spectrum

/-!
# Detecting the missing part of the centre

A linear projection on a finite-dimensional space need only be
supplemented on its kernel inside the centre. The complementary
components enter as a single additive error.
-/

open Module

namespace LedrappierYoung.Excess

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem detect (W : Submodule ℝ E) (D : E →L[ℝ] F) {r : ℕ}
    (hr : finrank ℝ (W ⊓ LinearMap.ker D.toLinearMap : Submodule ℝ E) = r) :
    ∃ (p : E →L[ℝ] V(r)) (C : ℝ), 0 < C ∧
      ∀ v, ∀ u ∈ W, ‖v‖ ≤ C * (‖p v‖ + ‖D v‖) + C * ‖v - u‖ := by
  let K := W ⊓ LinearMap.ker D.toLinearMap
  let e : K ≃ₗ[ℝ] V(r) := LinearEquiv.ofFinrankEq _ _ (hr.trans finrank_euclideanSpace_fin.symm)
  obtain ⟨p₀, hp⟩ := e.toLinearMap.exists_extend
  let p := p₀.toContinuousLinearMap
  let Z := p.prod D
  let B := Z.toLinearMap.comp W.subtype
  have hB : LinearMap.ker B = ⊥ := by
    refine bot_unique fun u hu => ?_
    have hz : (p u.val, D u.val) = (0, 0) := hu
    have hk : u.val ∈ K := ⟨u.property, congrArg Prod.snd hz⟩
    have he : e ⟨u.val, hk⟩ = 0 := by
      change e.toLinearMap _ = _
      rw [← hp]
      exact congrArg Prod.fst hz
    exact Subtype.ext (congrArg (fun w : K => w.val) (e.map_eq_zero_iff.mp he))
  obtain ⟨g, hg⟩ := B.exists_leftInverse_of_injective hB
  let R := (W.subtype.comp g).toContinuousLinearMap
  let A := ContinuousLinearMap.id ℝ E - R.comp Z
  have hA (u : E) (hu : u ∈ W) : A u = 0 := by
    change u - R (Z u) = 0
    apply sub_eq_zero.mpr
    have h := LinearMap.congr_fun hg (⟨u,hu⟩ : W)
    exact congrArg Subtype.val h.symm
  let C := max 1 (max ‖R‖ ‖A‖)
  refine ⟨p, C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro v u hu
  have he : R (Z v) + A (v-u) = v := by
    rw [map_sub, hA u hu, sub_zero]
    change R (Z v) + (v - R (Z v)) = v
    exact add_sub_cancel _ _
  refine (congrArg norm he.symm).trans_le ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · have hz : ‖Z v‖ ≤ ‖p v‖ + ‖D v‖ := by
      change max ‖p v‖ ‖D v‖ ≤ _
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact (R.le_opNorm _).trans (mul_le_mul (le_max_of_le_right (le_max_left _ _))
      hz (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))
  exact A.le_of_opNorm_le (le_max_of_le_right (le_max_right _ _)) _

end LedrappierYoung.Excess
