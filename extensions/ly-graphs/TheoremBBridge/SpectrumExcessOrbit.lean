import TheoremBBridge.Spectrum

/-!
# Bounding a component from the opposite endpoint

The inverse time slice contracts the transported component.
At that endpoint the angle estimate bounds the component by the full
image. This argument uses only the cocycle identity and invariance.
-/

open MeasureTheory ErgodicTheory Set Filter SmoothDynamics.PesinBlocks
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.Excess

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

private theorem clock {τ : X → ℝ} (hτ : Measurable τ) (x : X) (j : ℤ) :
    baseIter T hτ j x = orbit T j x := by
  induction j using Int.induction_on generalizing x with
  | zero => rw [baseIter_zero, orbit, zpow_zero, Equiv.Perm.one_apply]
  | succ n ih =>
    rw [baseIter_succ', ih, orbit_add]
    rw [show orbit T 1 x = T x by rw [orbit, zpow_one]; rfl]
  | pred n ih =>
    rw [baseIter_pred', ih, sub_eq_add_neg, orbit_add]
    rw [show orbit T (-1) x = T.symm x by rw [orbit, zpow_neg_one]; rfl]

private theorem undo (h : ∀ x, (A x).det ≠ 0) (x : X) (j : ℤ) (v : V) :
    mat (cocycleZ A T (-j) (orbit T j x)) (mat (cocycleZ A T j x) v) = v := by
  have hτ : Measurable (fun _ : X => (0 : ℝ)) := measurable_const
  rw [← mul_apply_eq_comp, ← map_mul, ← clock hτ, ← cocycleZ_add hτ h, neg_add_cancel,
    cocycleZ_zero, map_one, one_apply_eq_self]

theorem component (R : RegularSplitting μ T A U k lam E rank) {x : X} (hx : x ∈ U)
    (j : ℤ) (I : Finset (Fin k)) {C b : ℝ} (hc : 0 < C) (hb : 0 ≤ b)
    (ha : ∀ u ∈ (⨆ i ∈ I, E i (orbit T j x)), ∀ w ∈ (⨆ i ∈ Iᶜ, E i (orbit T j x)),
      ‖u‖ ≤ C * ‖u + w‖)
    (ht : ∀ u ∈ (⨆ i ∈ I, E i (orbit T j x)),
      C * ‖mat (cocycleZ A T (-j) (orbit T j x)) u‖ ≤ b * ‖u‖)
    {u w : V} (hu : u ∈ (⨆ i ∈ I, E i x)) (hw : w ∈ (⨆ i ∈ Iᶜ, E i x)) :
    ‖u‖ ≤ b * ‖mat (cocycleZ A T j x) (u + w)‖ := by
  have hu' := ((R.band I).transport hx hu j).2
  have hw' := ((R.band Iᶜ).transport hx hw j).2
  have ht' := ht _ hu'
  rw [undo (R.band I).det] at ht'
  rw [map_add]
  apply le_of_mul_le_mul_left _ hc
  rw [mul_left_comm]
  exact ht'.trans (mul_le_mul_of_nonneg_left (ha _ hu' _ hw') hb)

end LedrappierYoung.Excess
