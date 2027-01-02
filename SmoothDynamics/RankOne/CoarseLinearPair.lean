/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseCharacterStable
public import Mathlib.LinearAlgebra.Projection

/-!
# Complementary stable spaces for the two time directions

The sum of the forward and backward contracting spaces gives global
linear coordinates on the model. The same central projection identifies
both spaces, so no compatibility assumption on the two choices is needed.
-/

@[expose] public section

open Filter Function Multiplicative Topology

namespace SmoothDynamics.RankOne.Coarse

variable {k : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] {A : Multiplicative (Fin k → ℤ) →* (U ≃L[ℝ] U)}
    {a : Fin k → ℤ}

/-- The stable spaces at opposite elements are complementary. Their sum
map is a continuous linear equivalence, including in dimension zero. -/
theorem exists_stable_pair (ha : ModelHyperbolic (realAction A (ofAdd a))) :
    ∃ (V W : Submodule ℝ U) (e : (V × W) ≃L[ℝ] U),
      (∀ z, e z = z.1.val + z.2.val) ∧
      (∀ x, x ∈ V ↔ Tendsto (fun n : ℕ ↦ (A (ofAdd a))^[n] x) atTop (𝓝 0)) ∧
      (∀ x, x ∈ W ↔ Tendsto (fun n : ℕ ↦ (A (ofAdd (-a)))^[n] x) atTop (𝓝 0)) ∧
      IsCompl V W := by
  obtain ⟨P, hp, hs, hu⟩ := exists_stable_projection ha
  have hc : IsCompl (LinearMap.range P) (LinearMap.range (1 - P)) := by
    rw [← LinearMap.IsIdempotentElem.ker_eq_range_one_sub hp.idem]
    exact LinearMap.IsIdempotentElem.isCompl hp.idem
  have hreverse (Q : Module.End ℝ U) (hQ : CentralProjection A Q) (he : Q = P) :
      gelfandRadius (hQ.restrictAction (ofAdd (- -a))).toContinuousLinearMap < 1 := by
    subst Q
    rw [neg_neg]
    exact hs
  have ht := hreverse _ hp.compl.compl (sub_sub_cancel 1 P)
  exact ⟨LinearMap.range P, LinearMap.range (1 - P),
    (Submodule.prodEquivOfIsCompl _ _ hc).toContinuousLinearEquiv, fun _ ↦ rfl,
    hp.mem_range_iff_tendsto hs hu, hp.compl.mem_range_iff_tendsto hu ht, hc⟩

end SmoothDynamics.RankOne.Coarse
