module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Countably many projections detect all tangent planes

For any injective linear map between finite-dimensional real normed
spaces, composing with a suitable member of a fixed countable family
of projections gives an isomorphism. The family can be chosen before
the tangent map is specified.
-/

@[expose] public section

open Set TopologicalSpace

namespace InvariantGraphs

/-- A dense sequence suffices because the invertibility condition is open
and a left inverse witnesses nonemptiness. -/
theorem exists_projection_family (E U : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] :
    ∃ A : ℕ → E →L[ℝ] U, ∀ T : U →L[ℝ] E, Function.Injective T →
      ∃ n, ∃ e : U ≃L[ℝ] U, (A n).comp T = e.toContinuousLinearMap := by
  let := FiniteDimensional.completeSpace ℝ U
  refine ⟨denseSeq (E →L[ℝ] U), ?_⟩
  intro T hT
  let S := {P : E →L[ℝ] U | (P.comp T).IsInvertible}
  have hS : IsOpen S :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      (show Continuous (fun P : E →L[ℝ] U => P.comp T) from
        continuous_id.clm_comp continuous_const)
  obtain ⟨L, hL⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  have hn : S.Nonempty := by
    refine ⟨L.toContinuousLinearMap, ContinuousLinearEquiv.refl ℝ U, ?_⟩
    exact ContinuousLinearMap.ext fun v => (DFunLike.congr_fun hL v).symm
  obtain ⟨n, e, he⟩ := (denseRange_denseSeq _).exists_mem_open hS hn
  exact ⟨n, e, he.symm⟩

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

/-- Euclidean coordinates of a fixed target dimension, simultaneously
for all possible tangent injections. -/
theorem exists_dense_projection (k du : ℕ) :
    ∃ A : ℕ → E(k) →L[ℝ] E(du), ∀ T : E(du) →L[ℝ] E(k), Function.Injective T →
      ∃ n, ∃ e : E(du) ≃L[ℝ] E(du), (A n).comp T = e.toContinuousLinearMap :=
  exists_projection_family E(k) E(du)

end InvariantGraphs
