import PesinBridge.DSlopeComparisons

/-!
# Growth products and tracking on strong arcs

Keep the base geometry separate from the projective calculation.
The fast and center factors are unsigned. A local slope chart will
supply the signed multiplier that occurs in the affine recursion.
-/

open Filter Set InvariantGraphs InvariantGraphs.DOscillation

namespace LedrappierYoung.StrongArc

variable {X Z : Type} [MetricSpace X] [MetricSpace Z] {f : X ≃ X} {x : X}
    {u v : X → ℝ} {U V : ℕ → ℝ}

/-- Accumulated expansions along the two distinguished lines. -/
structure Products (f : X ≃ X) (x : X) (u v : X → ℝ) (U V : ℕ → ℝ) : Prop where
  expanding : ∀ y, 1 ≤ u y
  positive : ∀ y, 0 < v y
  dominated : ∀ y, v y ≤ u y
  fast_zero : U 0 = 1
  center_zero : V 0 = 1
  fast_succ : ∀ n, U (n+1) = U n * u (f^[n] x)
  center_succ : ∀ n, V (n+1) = V n * v (f^[n] x)

namespace Products

omit [MetricSpace X] in
theorem fast_one (h : Products f x u v U V) (n : ℕ) : 1 ≤ U n := by
  induction n with
  | zero => exact h.fast_zero.ge
  | succ n ih =>
    rw [h.fast_succ]
    exact one_le_mul_of_one_le_of_one_le ih (h.expanding _)

omit [MetricSpace X] in
theorem fast_pos (h : Products f x u v U V) (n : ℕ) : 0 < U n := zero_lt_one.trans_le (h.fast_one n)

omit [MetricSpace X] in
theorem center_pos (h : Products f x u v U V) (n : ℕ) : 0 < V n := by
  induction n with
  | zero => rw [h.center_zero]; exact one_pos
  | succ n ih => rw [h.center_succ]; exact mul_pos ih (h.positive _)

omit [MetricSpace X] in
theorem fast_mono (h : Products f x u v U V) : Monotone U := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [h.fast_succ]
  exact le_mul_of_one_le_right (h.fast_pos i).le (h.expanding _)

omit [MetricSpace X] in
theorem step_ratio (h : Products f x u v U V) (i : ℕ) :
    (U (i+1) / V (i+1)) / (U i / V i) = u (f^[i] x) / v (f^[i] x) := by
  rw [h.fast_succ, h.center_succ]
  have hu := h.fast_pos i
  have hv := h.center_pos i
  have hp := h.positive (f^[i] x)
  field_simp

omit [MetricSpace X] in
theorem step_one (h : Products f x u v U V) (i : ℕ) :
    1 ≤ (U (i+1) / V (i+1)) / (U i / V i) := by
  rw [h.step_ratio]
  exact (one_le_div (h.positive _)).mpr (h.dominated _)

omit [MetricSpace X] in
theorem ratio_mono (h : Products f x u v U V) : Monotone (fun n => U n / V n) :=
  monotone_nat_of_le_succ fun i =>
    (one_le_div (div_pos (h.fast_pos i) (h.center_pos i))).mp (h.step_one i)

omit [MetricSpace X] in
theorem ratio_one (h : Products f x u v U V) (n : ℕ) : 1 ≤ U n / V n := by
  have hm := h.ratio_mono (Nat.zero_le n)
  simpa only [h.fast_zero, h.center_zero, div_one] using hm

omit [MetricSpace X] in
/-- At a return to a backward center block, the strong-arc contraction
beats the inverse projective expansion by a geometric factor. -/
theorem fast_ratio_le (h : Products f x u v U V) {i n : ℕ} {b : ℝ}
    (hb : V i / V n ≤ b) :
    U i / U n ≤ (U (i+1) / V (i+1)) / (U n / V n) * b := by
  have hi := h.fast_pos i
  have hn := h.fast_pos n
  have hvi := h.center_pos i
  have hvn := h.center_pos n
  calc
    U i / U n = (U i / V i) / (U n / V n) * (V i / V n) := by field_simp
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (h.ratio_mono (Nat.le_succ i))
        (div_pos hn hvn).le) hb (div_pos hvi hvn).le
      (div_pos (div_pos (h.fast_pos _) (h.center_pos _)) (div_pos hn hvn)).le

end Products

/-- Constants in the two base-distance estimates and the backward
center estimate. These constants can be chosen uniformly on a block. -/
structure TrackingBounds where
  B : ℝ
  Q : ℝ
  q : ℝ
  hB : 1 ≤ B
  hQ : 1 ≤ Q
  hq : 0 ≤ q
  hqlt : q < 1

/-- Base estimates at one origin. Distances refer solely to the base
points, with no information on the positions of neighboring lines. -/
structure Tracking (f : X ≃ X) (arc : X → ℝ → X) (t : ℝ) (G : Set X)
    (b : TrackingBounds) (R η : ℝ) (x : X) (U V : ℕ → ℝ) : Prop where
  pull : ∀ n, f^[n] x ∈ G → ∀ s : ℝ, |s| < R →
    let y := f.symm^[n] (arc (f^[n] x) s)
    y ∈ leafBall f t (b.B * R / U n) x ∧ ∀ i ≤ n,
      dist (f^[i] x) (f^[i] y) ≤ b.B * |s| * (U i / U n)
  small : ∀ n, f^[n] x ∈ G → ∀ r : ℝ, 0 < r → r * U n ≤ η → ∀ y ∈ leafBall f t r x,
    (∀ i ≤ n, dist (f^[i] x) (f^[i] y) ≤ b.B * r * U i) ∧
      ∀ i : ℕ, dist (f.symm^[i] x) (f.symm^[i] y) ≤ b.B * r
  center : ∀ n, f^[n] x ∈ G → ∀ i < n, V i / V n ≤ b.Q * b.q ^ (n-1-i)

/-- A pair of scalar coordinates, based at the first point. Their
one-step errors are measured in the ambient metric. -/
structure LocalSlopes (f : X ≃ X) (line : X → Z) (u v : X → ℝ) where
  slow : X → X → ℝ
  fast : X → X → ℝ
  coeff : X → ℝ
  L : ℝ
  K : ℝ
  M : ℝ
  θ : ℝ
  ρ : ℝ
  hL : 0 < L
  hK : 0 ≤ K
  hθ : 0 ≤ θ
  hθlt : θ < 1
  hρ : 0 < ρ
  magnitude : ∀ x, |coeff x| = u x / v x
  bound : ∀ x y, dist x y ≤ ρ → |slow x y| ≤ M ∧ |fast x y| ≤ M
  lower : ∀ x y, dist x y ≤ ρ →
    |slow x y| ≤ L * dist (line x) (line y) ∧ |fast x y| ≤ L * dist (line x) (line y)
  upper : ∀ x y, dist x y ≤ ρ →
    dist (line x) (line y) ≤ L * (|slow x y| + |fast x y|)
  step : ∀ x y, dist x y ≤ ρ → dist (f x) (f y) ≤ ρ →
    |fast (f x) (f y) - coeff x * fast x y| ≤ K * dist x y ∧
      |slow (f x) (f y)| ≤ θ * |slow x y| + K * dist x y

variable {line : X → Z}

noncomputable def LocalSlopes.params (H : LocalSlopes f line u v) (b : TrackingBounds) :
    SlopeConstants :=
  ⟨H.L, H.K * b.B * b.Q, H.K * b.B, b.q, H.θ, H.hL,
    mul_nonneg (mul_nonneg H.hK (zero_le_one.trans b.hB)) (zero_le_one.trans b.hQ),
    mul_nonneg H.hK (zero_le_one.trans b.hB), b.hq, b.hqlt, H.hθ, H.hθlt⟩

end LedrappierYoung.StrongArc
