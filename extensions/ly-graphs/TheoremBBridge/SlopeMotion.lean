import TheoremBBridge.SlopeAngle

/-!
# A signed projective step from a Lipschitz linear cocycle

Write the nearby center representative in the frame at the reference
point. The off-diagonal terms come from one difference of derivatives
in the fixed trivialization. Only the center column at the nearby point
is applied to this difference.
-/

open Filter Set InvariantGraphs.CenterProjective InvariantGraphs.ExampleVertical
open InvariantGraphs.ExampleProjective InvariantGraphs.SlopeSum

namespace LedrappierYoung.StrongArc

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : Type} [MetricSpace X] {E : X → H ≃L[ℝ] W}
    {f : X ≃ X} {A : X → W ≃L[ℝ] W} {d : X → Fin 3 → ℝ}

/-- The center denominator is bounded away from zero, the stable line
is relatively contracted and the fast line dominates both. -/
structure Motion (f : X ≃ X) (A : X → W ≃L[ℝ] W) (E : X → H ≃L[ℝ] W)
    (d : X → Fin 3 → ℝ) extends Axes E where
  step : ∀ x i, A x (E x (axis i)) = d x i • E (f x) (axis i)
  L : ℝ
  hL : 0 ≤ L
  lip : ∀ x y w, ‖w‖ = 1 → ‖A y w - A x w‖ ≤ L * dist x y
  m : ℝ
  hm : 0 < m
  center : ∀ x, m ≤ |d x 1|
  θ : ℝ
  hθ : 0 ≤ θ
  hθlt : θ < 1
  slow : ∀ x, |d x 0 / d x 1| ≤ θ
  fast : ∀ x, 1 ≤ |d x 2|
  dominated : ∀ x, |d x 1| ≤ |d x 2|

private theorem row_bound {a b a' z z' u c j m δ : ℝ}
    (hm : 0 < m) (hb : m ≤ |b|) (hz : 1/2 ≤ |z|) (hh : |a' / z'| ≤ 1)
    (hu : |u| ≤ δ) (hc : |c| ≤ δ) (hj : j ≠ 0) (hz' : z' ≠ 0)
    {p : ℝ} (hr : j * a' = p * a + u) (hd : j * z' = b * z + c) :
    |a' / z' - p / b * (a / z)| ≤ (4/m) * δ := by
  have hpos : 0 < |b*z| := by
    rw [abs_mul]
    exact mul_pos (hm.trans_le hb) (by linarith only [hz])
  have hb' : b ≠ 0 := abs_pos.mp (hm.trans_le hb)
  have hz₀ : z ≠ 0 := abs_pos.mp (by linarith only [hz])
  have hδ := (abs_nonneg _).trans hc
  have hbz : m*(1/2) ≤ |b*z| := by
    rw [abs_mul]
    exact mul_le_mul hb hz (by norm_num) (abs_nonneg _)
  have bound (v : ℝ) (hv : |v| ≤ δ) : |v / (b*z)| ≤ δ / (m*(1/2)) := by
    rw [abs_div]
    exact div_le_div₀ hδ hv (by positivity) hbz
  have hid : 1 + c / (b*z) = j*z' / (b*z) := by
    rw [hd, add_div, div_self (abs_pos.mp hpos)]
  have he : a' / z' = (p / b * (a / z) + u / (b*z)) / (1 + c / (b*z)) := by
    rw [hid, div_mul_div_comm, ← add_div, ← hr]
    field_simp
  refine (signed_error hh (bound _ hu) (bound _ hc) ?_ he).trans_eq ?_
  · rw [hid]
    exact div_ne_zero (mul_ne_zero hj hz') (mul_ne_zero hb' hz₀)
  · field_simp
    ring

namespace Motion

theorem diagonal (P : Motion f A E d) (x : X) (p : H) :
    A x (E x p) = E (f x) ((d x 0 * p.1.1, d x 2 * p.1.2), d x 1 * p.2) := by
  have he (w : H) : w = w.1.1 • axis 0 + w.1.2 • axis 2 + w.2 • axis 1 := by
    ext <;> simp [axis]
  conv_lhs => rw [he p]
  conv_rhs => rw [he ((d x 0 * p.1.1, d x 2 * p.1.2), d x 1 * p.2)]
  simp only [map_add, map_smul, P.step, smul_smul, mul_comm]

/-- Uniform row errors, in homogeneous coordinates, before division. -/
theorem homogeneous (P : Motion f A E d) (x y : X) :
    let p := coordinates E x y
    ∃ r : H, ‖r‖ ≤ P.K * P.L * dist x y ∧
      d y 1 • coordinates E (f x) (f y) =
        ((d x 0 * p.1.1, d x 2 * p.1.2), d x 1 * p.2) + r := by
  let w := E y (axis 1)
  let r := (E (f x)).symm (A y w - A x w)
  refine ⟨r, ?_, ?_⟩
  · rw [mul_assoc]
    exact (P.inv _ _).trans (mul_le_mul_of_nonneg_left (P.lip x y w (P.unit y 1)) P.positive.le)
  · dsimp only [r, w]
    apply (E (f x)).injective
    rw [map_smul, map_add, ContinuousLinearEquiv.apply_symm_apply, ← P.diagonal]
    simp only [coordinates, ContinuousLinearEquiv.apply_symm_apply, P.step]
    abel

def error (P : Motion f A E d) : ℝ := 4/P.m * (P.K * P.L)

theorem error_nonneg (P : Motion f A E d) : 0 ≤ P.error :=
  mul_nonneg (div_nonneg (by norm_num) P.hm.le) (mul_nonneg P.positive.le P.hL)

/-- In affine coordinates, both errors are linear in the base distance. -/
theorem signed_step (P : Motion f A E d) {x y : X}
    (h : P.K * centerChord E x y ≤ 1/2)
    (h' : P.K * centerChord E (f x) (f y) ≤ 1/2) :
    |fastSlope E (f x) (f y) - d x 2 / d x 1 * fastSlope E x y| ≤ P.error * dist x y ∧
    |slowSlope E (f x) (f y)| ≤ P.θ * |slowSlope E x y| + P.error * dist x y := by
  obtain ⟨hz, _, _⟩ := P.local_bounds h
  obtain ⟨hz', hs, hu⟩ := P.local_bounds h'
  have hne : (coordinates E (f x) (f y)).2 ≠ 0 := abs_pos.mp (by linarith only [hz'])
  have hc : d y 1 ≠ 0 := abs_pos.mp (P.hm.trans_le (P.center y))
  have hh : 2 * P.K * centerChord E (f x) (f y) ≤ 1 := by
    rw [mul_assoc]
    linarith only [h']
  obtain ⟨r, hbound, he⟩ := P.homogeneous x y
  obtain ⟨h₀, h₂, h₁⟩ := Axes.components r
  have hd : d y 1 * (coordinates E (f x) (f y)).2 =
      d x 1 * (coordinates E x y).2 + r.2 := congrArg Prod.snd he
  rw [error, mul_assoc]
  constructor
  · exact row_bound P.hm (P.center x) hz (hu.trans hh) (h₂.trans hbound) (h₁.trans hbound)
      hc hne (congrArg (fun v : H => v.1.2) he) hd
  · exact stable_step (P.slow x) (row_bound P.hm (P.center x) hz (hs.trans hh)
      (h₀.trans hbound) (h₁.trans hbound) hc hne (congrArg (fun v : H => v.1.1) he) hd)

end Motion

end

end LedrappierYoung.StrongArc
