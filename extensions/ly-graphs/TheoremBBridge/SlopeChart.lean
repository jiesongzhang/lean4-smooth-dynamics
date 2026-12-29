import TheoremBBridge.SlopeMotion
import TheoremBBridge.SlopeAssembly

/-!
# From angular comparison to a local slope chart

Compactness is needed only to choose one radius where the center
denominator is large. The angular comparison uses the unoriented
chord, so the individual frames can have arbitrary signs.
-/

open Filter Set InvariantGraphs.CenterProjective InvariantGraphs.ExampleVertical
open InvariantGraphs.ExampleProjective

namespace LedrappierYoung.StrongArc

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X Z : Type} [MetricSpace X] [MetricSpace Z] {E : X → H ≃L[ℝ] W}
    {f : X ≃ X} {A : X → W ≃L[ℝ] W} {d : X → Fin 3 → ℝ} {line : X → Z}

/-- Local equivalence between the chosen metric on lines and the chord. -/
structure AngleComparison (E : X → H ≃L[ℝ] W) (line : X → Z) where
  B : ℝ
  hB : 1 ≤ B
  r : ℝ
  hr : 0 < r
  lower : ∀ x y, dist x y ≤ r → centerChord E x y ≤ B * dist (line x) (line y)
  upper : ∀ x y, dist x y ≤ r → dist (line x) (line y) ≤ B * centerChord E x y

/-- In an oriented unit field, the two distances coincide locally. -/
def AngleComparison.oriented (e : Axes E)
    (h : UniformContinuous (fun x => E x (axis 1))) :
    AngleComparison E (fun x => E x (axis 1)) := by
  let r := Classical.choose (Metric.uniformContinuous_iff.mp h 1 zero_lt_one)
  have hr : 0 < r ∧ ∀ ⦃x y : X⦄, dist x y < r →
      dist (E x (axis 1)) (E y (axis 1)) < 1 :=
    Classical.choose_spec (Metric.uniformContinuous_iff.mp h 1 zero_lt_one)
  refine ⟨1, le_rfl, r/2, half_pos hr.1, ?_, ?_⟩
  · intro x y _
    rw [one_mul, dist_comm, dist_eq_norm]
    exact min_le_left _ _
  · intro x y hxy
    have h₁ := hr.2 (hxy.trans_lt (half_lt_self hr.1))
    rw [dist_comm, dist_eq_norm] at h₁
    rw [one_mul, dist_comm, dist_eq_norm]
    apply le_min le_rfl
    let u := E x (axis 1)
    let v := E y (axis 1)
    have ht := norm_sub_le (v + u) (v - u)
    rw [show v + u - (v - u) = (2:ℝ) • u by rw [two_smul]; abel, norm_smul,
      show ‖u‖ = 1 from e.unit _ _, Real.norm_eq_abs, abs_of_pos zero_lt_two, mul_one] at ht
    change ‖v - u‖ < 1 at h₁
    change ‖v - u‖ ≤ ‖v + u‖
    linarith

namespace Motion

variable (P : Motion f A E d) (C : AngleComparison E line)
include P C

theorem exists_radius (hl : UniformContinuous line) :
    ∃ ρ > (0:ℝ), ρ ≤ C.r ∧ ∀ x y, dist x y ≤ ρ → P.K * centerChord E x y ≤ 1/2 := by
  have hp := mul_pos P.positive (zero_lt_one.trans_le C.hB)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hl ((1/2) / (P.K * C.B))
    (div_pos (by norm_num) hp)
  refine ⟨min C.r (δ/2), lt_min C.hr (half_pos hδ), min_le_left _ _, fun x y hxy => ?_⟩
  have hx := le_min_iff.mp hxy
  have hh := (lt_div_iff₀' hp).mp (hd (hx.2.trans_lt (half_lt_self hδ)))
  rw [mul_assoc] at hh
  exact (mul_le_mul_of_nonneg_left (C.lower _ _ hx.1) P.positive.le).trans hh.le

/-- The real one-step error constant is independent of all return times. -/
def chart (hl : UniformContinuous line) :
    LocalSlopes f line (fun x => |d x 2|) (fun x => |d x 1|) := by
  let ρ := (P.exists_radius C hl).choose
  have hr := (P.exists_radius C hl).choose_spec
  have hK := P.positive
  have hB := zero_lt_one.trans_le C.hB
  refine ⟨slowSlope E, fastSlope E, fun x => d x 2 / d x 1, 2 * P.K * P.K * C.B,
    P.error, 1, P.θ, ρ, by positivity, P.error_nonneg, P.hθ, P.hθlt, hr.1,
    fun _ => abs_div _ _, ?_, ?_, ?_, fun x y h h' => P.signed_step (hr.2.2 x y h)
      (hr.2.2 _ _ h')⟩
  · intro x y hxy
    have h := hr.2.2 x y hxy
    obtain ⟨_, ha, hw⟩ := P.local_bounds h
    have hb : 2 * P.K * centerChord E x y ≤ 1 := by rw [mul_assoc]; linarith only [h]
    exact ⟨ha.trans hb, hw.trans hb⟩
  · intro x y hxy
    obtain ⟨_, ha, hw⟩ := P.local_bounds (hr.2.2 x y hxy)
    have hb := mul_le_mul_of_nonneg_left (C.lower _ _ (hxy.trans hr.2.1))
      (mul_pos zero_lt_two hK).le
    have hb' := hb.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_pos zero_lt_two hK).le P.hK)
      (mul_nonneg hB.le dist_nonneg))
    rw [← mul_assoc] at hb'
    exact ⟨ha.trans hb', hw.trans hb'⟩
  · intro x y hxy
    have hz := (P.local_bounds (hr.2.2 x y hxy)).1
    have hn : (coordinates E x y).2 ≠ 0 := abs_pos.mp (by linarith only [hz])
    refine (C.upper _ _ (hxy.trans hr.2.1)).trans
      ((mul_le_mul_of_nonneg_left (P.chord_upper hn) hB.le).trans_eq ?_)
    ring

end Motion

end

end LedrappierYoung.StrongArc
