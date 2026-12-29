import TheoremBBridge.ExampleWindowCut
import PesinBridge.LabelRateDiameter

/-!
# Length of future base cylinders

A visit to one block bounds the expanding coordinate of the entire
future cylinder. This controls the coordinate even if the expanding
line outside the segment returns arbitrarily close to the center.
-/

open Filter Real Set MeasureTheory
open scoped Topology ENNReal NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t τ r : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

open SmoothDynamics.ConditionalCylinder SmoothDynamicsErgodic.ReturnWindow

theorem line_blocks (ht : 0 < t) {P : MeasurablePartition X} (p : FastAtoms haar T t P)
    {s : ℝ} (hs : 0 < s) (hl : s < log lam) :
    ∃ H : ℕ → Set X, (∀ n, MeasurableSet (H n)) ∧
      (∀ᵐ x ∂haar, ∀ᶠ n : ℕ in atTop, x ∈ H n) ∧
      ∀ n, ∀ x ∈ H n, ∀ y ∈ atom T P.index x n,
        ∃ u : ℝ, E u x = y ∧ |u| ≤ exp (-s * n) := by
  obtain ⟨R,D,hm,hp,hD⟩ := p.block
  obtain ⟨B,hB⟩ := tube_parameters ht R
  let H := fun n : ℕ =>
    ⋃ m ≤ n, ⋃ (_ : B * exp (-log lam * m) ≤ exp (-s * n)), T^[m] ⁻¹' D
  refine ⟨H,fun n => .iUnion fun m => .iUnion fun _ => .iUnion fun _ =>
    (ergodic_T.measurable.iterate m) hm,?_,?_⟩
  · filter_upwards [ae_hit ergodic_T hm hp] with x hx
    have ha := log_pos one_lt_lam
    obtain ⟨u,hu,hu'⟩ := exists_between ((div_lt_one ha).mpr hl)
    have hv := hx u 1 ((div_pos hs ha).trans hu) hu'
    have hlim := tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr ((div_lt_iff₀ ha).mp hu)))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hv, hlim.eventually (eventually_ge_atTop B)]
      with n hn hR
    obtain ⟨m, h₁, h₂, hm⟩ := hn
    rw [one_mul] at h₂
    have hmn : m ≤ n := Nat.cast_le.mp h₂.le
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmn, mem_iUnion.mpr ⟨?_, hm⟩⟩⟩
    refine (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le).trans ?_
    simp only [Function.comp_apply, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_lt_mul_of_pos_left h₁ ha]
  intro n x hx y hy
  obtain ⟨m,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hmn,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hr,hm⟩ := mem_iUnion.mp hx
  have hy' := SmoothDynamics.ConditionalCylinder.antitone p.increasing x hmn hy
  obtain ⟨u,he,hu⟩ := hB _ _ (hD (T^[m] x) hm (show T^[m] y ∈ P.atom (T^[m] x) from hy'))
  have hi : Function.LeftInverse (⇑T.symm) (⇑T) := T.left_inv
  have hz := congrArg (T.symm^[m]) he
  rw [inverse_E_iterate,hi.iterate m x,hi.iterate m y] at hz
  refine ⟨_,hz,?_⟩
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans hr

end
end LedrappierYoung.CatModel
