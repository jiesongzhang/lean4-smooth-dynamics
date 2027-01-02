/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseReturnStep
public import SmoothDynamics.RankOne.CoarseSummand
public import SmoothDynamics.RankOne.ExpansiveFactors
import Mathlib.Tactic.Positivity

/-!
# The lattice element used for absorption

Passing to a positive iterate on an original summand does not change
the lattice on which the final element is tested.
-/

@[expose] public section

open Bundle Filter Function Set Topology Multiplicative
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem contracting_power {T : Z ≃L[ℝ] Z}
    (hs : gelfandRadius T.toContinuousLinearMap < 1) {n : ℕ} (hn : 0 < n) :
    gelfandRadius (T ^ n).toContinuousLinearMap < 1 := by
  obtain ⟨C, r, hc, hr, hr', hb⟩ := model_decay hs hn
  refine lt_of_le_of_lt (gelfandRadius_le_of_bound (C := C) hr.le ?_) hr'
  intro j
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [clm_pow_iterate]
  simpa only [iterate_fixed (map_zero (T ^ n)) j, sub_zero] using hb j z 0

variable {k : ℕ} {X E H J W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace X] [ChartedSpace H X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [IsManifold I ∞ X] {e : X → W} [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [CompactSpace X] [AddAction (Fin k → ℤ) X] [NormedAddCommGroup J]
    [NormedSpace ℝ J] [FiniteDimensional ℝ J] {p : X → J → X}

/-- An arbitrary contracting element on the model gives some positive
multiple contracting on the realized leaves. Expansivity of this
multiple follows from the original Anosov element. -/
theorem summand_of_acts (α : (Fin k → ℤ) → X ≃ₘ⟮I, I⟯ X)
    (hα : ∀ m x, α m x = m +ᵥ x) {a : Fin k → ℤ} (ha : IsAnosov I (α a))
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (P : StableAtlas (α a).toEquiv p) (Q : ObservedLeaves (fun x ↦ e ∘ p x))
    (K : Marking X Z J) (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z))
    (hs : gelfandRadius (A (ofAdd a)).toContinuousLinearMap < 1)
    (h : ∀ m, Acts K p (fun x ↦ m +ᵥ x) (A (ofAdd m))) :
    ∃ S : Summand p Z k, S.A = A ∧ ∃ ε, ExpansiveAt (α S.a).toEquiv ε := by
  have hit (n : ℕ) : (α a).toEquiv^[n] = (fun x : X ↦ (n • a) +ᵥ x) := by
    funext x
    induction n with
    | zero => rw [zero_smul, zero_vadd, iterate_zero_apply]
    | succ n ih =>
      rw [iterate_succ_apply', ih, succ_nsmul', add_vadd]
      exact hα a _
  have hact (n : ℕ) : Acts K p (α a).toEquiv^[n] (A (ofAdd (n • a))) := by
    rw [hit]
    exact h _
  obtain ⟨n, hn, hc⟩ := contracting_step ha he hi P Q K _ hact
  have hs' : gelfandRadius (A (ofAdd (n • a))).toContinuousLinearMap < 1 := by
    rw [ofAdd_nsmul, map_pow]
    exact contracting_power hs hn
  rw [hit] at hc
  refine ⟨⟨K, A, n • a, hs', h, hc⟩, rfl, ?_⟩
  have heq : (α (n • a)).toEquiv = (α a).toEquiv ^ n := by
    apply Equiv.ext
    intro x
    rw [Equiv.Perm.coe_pow, hit]
    exact hα _ _
  change ∃ ε, ExpansiveAt (α (n • a)).toEquiv ε
  rw [heq]
  obtain ⟨ε, hε⟩ := ha.expansive
  exact hε.power (CompactSpace.uniformContinuous_of_continuous (α a).continuous)
    (CompactSpace.uniformContinuous_of_continuous (α a).symm.continuous) hn

end SmoothDynamics.RankOne.Coarse
