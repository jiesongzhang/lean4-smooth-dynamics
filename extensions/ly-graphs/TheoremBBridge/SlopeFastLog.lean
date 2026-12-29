import TheoremBBridge.SlopeFastGap

/-!
# Bounded logarithmic distortion from the dominated fast direction

The fast direction is allowed to be just continuous. Domination in the
past bounds its change along the strong arc. This in turn controls the
logarithm of the intrinsic fast expansion by the same displacement.
-/

open Filter Set InvariantGraphs.CenterProjective InvariantGraphs.ExampleVertical
open InvariantGraphs.ExampleProjective

namespace LedrappierYoung.StrongArc

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : Type} [MetricSpace X] {E : X → H ≃L[ℝ] W}
    {f : X ≃ X} {A : X → W ≃L[ℝ] W} {d : X → Fin 3 → ℝ}

private theorem log_difference {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log a - Real.log b ≤ |a-b| := by
  have ha' := one_pos.trans_le ha
  have hb' := one_pos.trans_le hb
  have h := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne', div_sub_one hb'.ne'] at h
  exact h.trans ((div_le_iff₀ hb').mpr
    ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hb)))

omit [NormedSpace ℝ W] in
private theorem norm_sub_scale (u v : W) :
    |‖u + v‖ - ‖v‖| ≤ ‖u‖ := by
  simpa only [add_sub_cancel_right] using abs_norm_sub_norm_le (u+v) v

namespace Motion

variable (P : Motion f A E d) (G : FastGap d)

include P in
theorem weight (x : X) : ‖A x (E x (axis 2))‖ = |d x 2| := by
  rw [P.step, norm_smul, P.unit, Real.norm_eq_abs, mul_one]

theorem transverse_image (x : X) (a c : ℝ) :
    ‖A x (E x ((a, 0), c))‖ ≤ P.K * (G.S * max |a| |c|) := by
  rw [P.diagonal]
  refine (P.bound _ _).trans (mul_le_mul_of_nonneg_left ?_ P.positive.le)
  simp only [mul_zero, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_mul,
    max_eq_left (mul_nonneg (abs_nonneg (d x 0)) (abs_nonneg a))]
  have h₀ := (P.dominated x).trans (G.upper x)
  have hS := zero_le_one.trans G.hS
  exact max_le (mul_le_mul ((P.slow_le_center x).trans h₀) (le_max_left _ _) (abs_nonneg _) hS)
    (mul_le_mul h₀ (le_max_right _ _) (abs_nonneg _) hS)

/-- Compare the two expansion factors before taking logarithms. -/
theorem fast_change (x y : X) :
    abs (|d y 2| - |d x 2|) ≤
      P.L * dist x y + 2 * P.K * G.S * transverse E x y := by
  let p := fastCoords E x y
  let z := p.1.2
  let w : H := ((p.1.1,0),p.2)
  let v := E y (axis 2)
  let u := E x (axis 2)
  have hv : ‖v‖ = 1 := P.unit y 2
  have hu : ‖u‖ = 1 := P.unit x 2
  have hw : ‖w‖ = transverse E x y := by
    simp only [w, transverse, p, Prod.norm_def, norm_zero, max_eq_left (abs_nonneg (fastCoords E x y).1.1),
      Real.norm_eq_abs]
  have he : v = E x w + z • u := by
    have h : p = w + z • axis 2 := by ext <;> simp [w, z, axis]
    change v = E x w + z • E x (axis 2)
    rw [← map_smul, ← map_add, ← h]
    exact ((E x).apply_symm_apply _).symm
  have hz : abs (1 - |z|) ≤ P.K * transverse E x y := by
    have h := (norm_sub_scale (E x w) (z • u)).trans (P.bound x w)
    rwa [← he, hv, hw, norm_smul, hu, mul_one, Real.norm_eq_abs] at h
  have h₁ : abs (|d y 2| - ‖A x v‖) ≤ P.L * dist x y := by
    rw [← P.weight y]
    exact (abs_norm_sub_norm_le _ _).trans (P.lip x y v hv)
  have h₂ : abs (‖A x v‖ - |z| * |d x 2|) ≤ P.K * (G.S * transverse E x y) := by
    rw [he, map_add, map_smul, ← P.weight x, ← Real.norm_eq_abs z, ← norm_smul]
    exact (norm_sub_scale _ _).trans (P.transverse_image G x p.1.1 p.2)
  have h₃ : abs (|z| * |d x 2| - |d x 2|) ≤ P.K * transverse E x y * G.S := by
    rw [← sub_one_mul, abs_mul, abs_abs, abs_sub_comm]
    exact mul_le_mul hz (G.upper _) (abs_nonneg _)
      (mul_nonneg P.positive.le (transverse_nonneg _ _ _))
  have h := (abs_sub_le _ ‖A x v‖ |d x 2|).trans (add_le_add h₁
    ((abs_sub_le _ (|z| * |d x 2|) _).trans (add_le_add h₂ h₃)))
  exact h.trans_eq (by ring)

def logBound := P.L + 2 * P.K * G.S * (P.K * P.L / (1-G.θ))

theorem logBound_nonneg : 0 ≤ P.logBound G :=
  add_nonneg P.hL (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two P.positive.le)
    (zero_le_one.trans G.hS)) (div_nonneg (mul_nonneg P.positive.le P.hL) (sub_nonneg.mpr G.hθlt.le)))

theorem log_change {x y : X} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ G.ρ)
    (hp : ∀ n : ℕ, dist (f.symm^[n] x) (f.symm^[n] y) ≤ r) :
    abs (Real.log |d x 2| - Real.log |d y 2|) ≤ P.logBound G * r := by
  have hc := P.transverse_past G hr hr' hp
  have h₁ := mul_le_mul_of_nonneg_left (show dist x y ≤ r from hp 0) P.hL
  have h₂ := mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg zero_le_two P.positive.le)
    (zero_le_one.trans G.hS))
  have hu : abs (|d y 2| - |d x 2|) ≤ P.logBound G * r :=
    (P.fast_change G x y).trans ((add_le_add h₁ h₂).trans_eq (by unfold logBound; ring))
  rw [abs_sub_comm, abs_le]
  exact ⟨neg_le.mp (by rw [neg_sub]; exact ((log_difference (P.fast x) (P.fast y)).trans
    (by rwa [abs_sub_comm])).trans_eq rfl), (log_difference (P.fast y) (P.fast x)).trans hu⟩

end Motion

end

end LedrappierYoung.StrongArc
