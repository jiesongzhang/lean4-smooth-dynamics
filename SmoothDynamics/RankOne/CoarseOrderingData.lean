/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseOrderingFlag
public import SmoothDynamics.RankOne.CoarseJordanWeights
public import SmoothDynamics.RankOne.CoarsePowers

/-!
# Ordering the coarse summands of the model

Start with invariant projections indexed by positive proportionality
classes. The contracting generator supplies negativity. The primary
decomposition supplies the uniform operator bound. Choosing a generic
direction and permuting these projections constructs the ordered data.
-/

@[expose] public section

open Filter Function Set Multiplicative Topology
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

variable {k N : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Every eigenfunctional has strictly negative weight on a contracting
element of the action. -/
theorem rowCharacter_negative
    {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)} {a : Fin k → ℤ}
    (ha : gelfandRadius (A (ofAdd a)).toContinuousLinearMap < 1)
    (χ) (h : χ ∈ charactersIn (rowAction A) ⊤) :
    characterWeight χ (latticePoint a) < 0 := by
  obtain ⟨f, _, hf, hχ⟩ := h
  rw [← Real.exp_lt_one_iff, exp_characterWeight]
  obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
    by_contra! h
    exact hf (ContinuousLinearMap.ext h)
  let T := A (ofAdd a)
  have he (x : Z) : f (T x) = χ (ofAdd a) * f x :=
    congrArg (fun u : Z →L[ℝ] ℂ ↦ u x) (hχ (ofAdd a))
  have hi (n : ℕ) : f ((T ^ 1)^[n] z) = χ (ofAdd a) ^ n * f z := by
    rw [pow_one]
    induction n with
    | zero => rw [iterate_zero_apply, pow_zero, one_mul]
    | succ n ih => rw [iterate_succ_apply', he, ih, pow_succ', mul_assoc]
  obtain ⟨B, q, _, hq, hq', hB⟩ := model_decay ha (m := 1) one_pos
  have ht : Tendsto (fun n : ℕ ↦ ‖f‖ * (B * q ^ n * ‖z‖)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul B).mul_const ‖z‖).const_mul ‖f‖
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))).exists
  have hs : ‖(T ^ 1)^[n] z‖ ≤ B * q ^ n * ‖z‖ := by
    simpa only [iterate_fixed (map_zero (A (ofAdd a) ^ 1)) n, sub_zero] using hB n z 0
  have hu := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  rw [hi, norm_mul, norm_pow] at hu
  by_contra! h
  exact (not_le_of_gt (hu.trans_lt hn)) (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h))

theorem projectionWeights_negative (L : LinearFlag Z N)
    {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)} {a : Fin k → ℤ}
    (ha : gelfandRadius (A (ofAdd a)).toContinuousLinearMap < 1)
    (i : Fin N) (φ) (hφ : φ ∈ projectionWeights L A i) :
    φ (latticePoint a) < 0 := by
  obtain ⟨χ, ⟨f, _, hf, hχ⟩, rfl⟩ := hφ
  exact rowCharacter_negative ha χ ⟨f, Submodule.mem_top, hf, hχ⟩

universe u

variable {M E H : Type*} {J Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup J] [NormedSpace ℝ J] {e : M → Y} {p : M → J → M}

/-- The real invariant projections group the dual characters by positive
proportionality. The order, rates and choice of wall directions are free. -/
structure UnorderedData (D : Generator I e p Z N) (k : ℕ) [AddAction (Fin k → ℤ) M] where
  α : (Fin k → ℤ) → M ≃ₘ⟮I, I⟯ M
  act : ∀ m x, α m x = m +ᵥ x
  A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)
  a : Fin k → ℤ
  source : ∀ x, D.F x = a +ᵥ x
  model : D.A = A (ofAdd a)
  expansive : ∃ ε, ExpansiveAt D.F.toEquiv ε
  acts : ∀ m, Acts D.marking p (fun x ↦ m +ᵥ x) (A (ofAdd m))
  preserves : ∀ m, D.flag.Preserved (A (ofAdd m))
  nonzero : ∀ i : Fin N, D.flag.P i.val ≠ 0
  proportional : ∀ i, ∀ φ ∈ projectionWeights D.flag A i,
    ∀ ψ ∈ projectionWeights D.flag A i, ∃ t : ℝ, 0 < t ∧ ψ = t • φ
  separated : ∀ i j, i ≠ j → ∀ φ ∈ projectionWeights D.flag A i,
    ∀ ψ ∈ projectionWeights D.flag A j, ∀ t : ℝ, 0 < t → ψ ≠ t • φ

variable [AddAction (Fin k → ℤ) M] {D : Generator I e p Z N}

/-- One permutation works for the full lattice. The representation and
the choice of the contracting element are unchanged. -/
theorem UnorderedData.reorder [FiniteDimensional ℝ Z] (R : UnorderedData D k) :
    ∃ (τ : Equiv.Perm (Fin N)) (S : LatticeData (D.reorder τ) k), S.A = R.A ∧
      S.a = R.a ∧ S.W = projectionWeights D.flag R.A ∘ τ := by
  have ha : gelfandRadius (R.A (ofAdd R.a)).toContinuousLinearMap < 1 := by
    rw [← R.model]
    exact D.stable
  have hneg := projectionWeights_negative D.flag ha
  obtain ⟨τ, w, s, hs, hr⟩ := exists_slope_order (projectionWeights D.flag R.A)
    (latticePoint R.a) (fun i ↦ projectionWeights_nonempty R.preserves (R.nonzero i))
    hneg R.proportional R.separated
  let S : LatticeData (D.reorder τ) k :=
    { α := R.α
      act := R.act
      A := R.A
      a := R.a
      source := R.source
      model := R.model
      expansive := R.expansive
      acts := R.acts
      preserves := fun m ↦ (R.preserves m).reorder τ
      W := projectionWeights D.flag R.A ∘ τ
      bound := (WeightBound.of_preserved R.preserves R.nonzero).reorder τ
      w := w
      slope := s
      ordered := hs
      negative := fun i ↦ hneg (τ i)
      ratio := hr
      proportional := fun i ↦ R.proportional (τ i) }
  exact ⟨τ, S, rfl, rfl, rfl⟩

end SmoothDynamics.RankOne.Coarse
