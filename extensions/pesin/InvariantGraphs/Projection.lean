module

public import InvariantGraphs.Leaves
public import InvariantGraphs.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-! # Fast sets and projection in a common Lyapunov gap -/

open Filter Set
open scoped NNReal

namespace InvariantGraphs

variable {X M N : Type*} [MetricSpace X] [MetricSpace M] [MetricSpace N]

/-- Exponential form of the fast-set condition (2.1). A multiplicative
constant is allowed, and the inequality on the rate is strict. -/
def FastLeaf (T : X ≃ X) (τ : ℝ) (x : X) : Set X :=
  {y | ∃ c : ℝ, τ < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
    dist (T.symm^[n] x) (T.symm^[n] y) ≤ K * Real.exp (-c * n)}

/-- Shifting the backward trajectory by one step changes only the constant. -/
theorem fast_shift (T : X ≃ X) (τ : ℝ) (x : X) :
    T '' FastLeaf T τ x = FastLeaf T τ (T x) := by
  apply Subset.antisymm
  · rintro _ ⟨y, ⟨c, hc, K, hK, h⟩, rfl⟩
    refine ⟨c, hc, K * Real.exp c, mul_nonneg hK (Real.exp_pos _).le, ?_⟩
    obtain ⟨j, hj⟩ := eventually_atTop.mp h
    refine eventually_atTop.mpr ⟨j + 1, ?_⟩
    rintro (_ | n) hn
    · omega
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, mul_assoc, ← Real.exp_add, Nat.cast_succ,
      show c + -c * ((n : ℝ) + 1) = -c * n by ring]
    exact hj n (by omega)
  · rintro y ⟨c, hc, K, hK, h⟩
    refine ⟨T.symm y, ⟨c, hc, K * Real.exp (-c), mul_nonneg hK (Real.exp_pos _).le, ?_⟩,
      T.apply_symm_apply y⟩
    obtain ⟨j, hj⟩ := eventually_atTop.mp h
    refine eventually_atTop.mpr ⟨j, fun n hn => ?_⟩
    have h' := hj (n + 1) (by omega)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Equiv.symm_apply_apply,
      Nat.cast_succ, show -c * ((n : ℝ) + 1) = -c + -c * n by ring, Real.exp_add,
      ← mul_assoc] at h'
    exact h'

/-- The global inclusion of Lemma 2.1, with no differentiability assumptions. -/
theorem fast_projection (S : LeafSystem M N) {L : ℝ≥0} (hl : LipschitzWith L S.π)
    (τ : ℝ) (z : N) : S.π '' FastLeaf S.F τ z ⊆ FastLeaf S.f τ (S.π z) := by
  have comm : Function.Semiconj S.π S.F.symm S.f.symm := by
    intro w
    apply S.f.injective
    rw [← S.proj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rintro _ ⟨w, ⟨c, hc, K, hK, h⟩, rfl⟩
  refine ⟨c, hc, L.val * K, mul_nonneg L.property hK, ?_⟩
  filter_upwards [h] with n hn
  rw [← comm.iterate_right n z, ← comm.iterate_right n w, mul_assoc]
  exact (hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hn L.property)

/-- Realization of the selected pair of leaves by one common threshold. -/
structure FastSets (S : LeafSystem M N) (sp : Spectrum) where
  τ : ℝ
  pos : 0 < τ
  below : τ < sp.a
  above : ∀ j, sp.k < j → j ≤ sp.q → sp.rate j < τ
  base : ∀ x, S.W x = FastLeaf S.f τ x
  up : ∀ z, S.V z = FastLeaf S.F τ z

namespace FastSets

variable {S : LeafSystem M N} {sp : Spectrum} (G : FastSets S sp)

include G

theorem lifted_image (x : M) : S.V (S.Φ (S.f x)) ⊆ S.F '' S.V (S.Φ x) := by
  rw [S.lift, G.up, G.up, fast_shift]

theorem projection {L : ℝ≥0} (hl : LipschitzWith L S.π) (z : N) :
    S.π '' S.V z ⊆ S.W (S.π z) := by
  rw [G.up, G.base]
  exact fast_projection S hl G.τ z

end FastSets
end InvariantGraphs
