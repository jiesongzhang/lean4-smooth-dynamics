import TheoremBBridge.SlopeCoverage
import TheoremBBridge.SlopeFrame

/-!
# Strong-arc comparison without slope recurrence hypotheses

The uniform error constants come from the derivative, a local angle
comparison, one inverse arc map and a backward center block. Only the
radius for representing all intrinsic displacements depends on the origin.
-/

open Filter Set InvariantGraphs InvariantGraphs.CenterProjective InvariantGraphs.DOscillation
open InvariantGraphs.ExampleProjective

namespace LedrappierYoung.StrongArc

noncomputable section

variable {X Z : Type} [MetricSpace X] [MetricSpace Z] {f : X ≃ X} {x : X} {G : Set X}
    {arc : X → ℝ → X} {line : X → Z} {u v : X → ℝ} {U V : ℕ → ℝ}
    {t R : ℝ}

/-- Product of the forward center expansions on a segment ending at y. -/
def pastProduct (f : X ≃ X) (v : X → ℝ) : ℕ → X → ℝ
  | 0, _ => 1
  | n+1, y => pastProduct f v n (f.symm y) * v (f.symm y)

/-- A positive center block is only used at the return point. -/
structure BackwardBlock (f : X ≃ X) (v : X → ℝ) (G : Set X) where
  Q : ℝ
  q : ℝ
  hQ : 1 ≤ Q
  hq : 0 ≤ q
  hqlt : q < 1
  bound : ∀ y ∈ G, ∀ n : ℕ, 1 ≤ Q * q ^ n * pastProduct f v n y

omit [MetricSpace X] in
theorem Products.past_eq (P : Products f x u v U V) (i k : ℕ) :
    V i * pastProduct f v k (f^[i+k] x) = V (i+k) := by
  induction k with
  | zero => rw [pastProduct, mul_one, add_zero]
  | succ k ih =>
    rw [Nat.add_succ i k, pastProduct, Function.iterate_succ_apply', Equiv.symm_apply_apply,
      ← mul_assoc, ih, P.center_succ]

omit [MetricSpace X] in
theorem BackwardBlock.ratio (D : BackwardBlock f v G) (P : Products f x u v U V)
    (n : ℕ) (hn : f^[n] x ∈ G) (i : ℕ) (hi : i < n) :
    V i / V n ≤ D.Q * D.q ^ (n-1-i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have hh := D.bound _ hn k
  have hq := pow_le_pow_of_le_one D.hq D.hqlt.le (show i+k-1-i ≤ k by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (zero_le_one.trans D.hQ))
  rw [div_le_iff₀ (P.center_pos _), ← P.past_eq i k, mul_left_comm]
  exact le_mul_of_one_le_right (P.center_pos _).le hh

namespace ArcMap

variable (C : ArcMap f arc t u) (D : BackwardBlock f v G)

def trackingBounds : TrackingBounds :=
  ⟨C.factor, D.Q, D.q, C.factor_one, D.hQ, D.hq, D.hqlt⟩

theorem tracking (P : Products f x u v U V) (hcov : C.Covers x) (hr : R ≤ C.r) (hR : 0 < R) :
    ∃ η, 0 < η ∧ η ≤ R ∧ Tracking f arc t G (C.trackingBounds D) R η x U V := by
  obtain ⟨δ, hδ, h⟩ := hcov
  have hd := one_pos.trans_le C.first_le
  refine ⟨min (min δ R) (C.r / (C.B * C.potential C.r)),
    lt_min (lt_min hδ hR) (div_pos C.hr hd), min_le_of_left_le (min_le_right _ _),
    fun n _ _ hs => C.pull_dist P n hs hr, ?_, D.ratio P⟩
  intro n _ r hr' hs y hy
  obtain ⟨hδ', hh⟩ := le_min_iff.mp hs
  have hrad := ((le_mul_of_one_le_right hr'.le (P.fast_one n)).trans hδ').trans
    (min_le_left _ _)
  obtain ⟨z, hz, he⟩ := h r hr' hrad y hy
  exact C.small_dist P n hz he hr' ((le_div_iff₀' hd).mp hh)

def radius (H : LocalSlopes f line u v) : ℝ := min C.r (H.ρ / C.factor)

theorem radius_pos (H : LocalSlopes f line u v) : 0 < C.radius H :=
  lt_min C.hr (div_pos H.hρ (zero_lt_one.trans_le C.factor_one))

theorem comparisons (H : LocalSlopes f line u v) (P : Products f x u v U V)
    (hcov : C.Covers x) (hR : 0 < R) (hr : R ≤ C.radius H) :
    SlopeComparisons f t line arc G (H.params (C.trackingBounds D)) R x U V := by
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr
  obtain ⟨η, hη, hη', T⟩ := C.tracking D P hcov hr₁ hR
  have hp := zero_lt_one.trans_le C.factor_one
  exact H.comparisons P T hR hη ((le_div_iff₀' hp).mp hr₂)
    ((le_div_iff₀' hp).mp (hη'.trans hr₂))

end ArcMap

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {E : X → H ≃L[ℝ] W} {A : X → W ≃L[ℝ] W} {d : X → Fin 3 → ℝ}
    {A' : ℕ → W ≃L[ℝ] W} {e : ℕ → H ≃L[ℝ] W} {fac : ℕ → Fin 3 → ℝ}

/-- This produces the complete slope field of a center orbit. -/
theorem Motion.slope_comparisons (P : Motion f A E d) (D : AngleComparison E line)
    (hl : UniformContinuous line) (C : ArcMap f arc t (fun y => |d y 2|))
    (B : BackwardBlock f (fun y => |d y 1|) G) (hcov : C.Covers x)
    (hR : 0 < R) (hr : R ≤ C.radius (P.chart D hl)) (h : InvariantFrame A' e fac)
    (hu : ∀ i, |fac i 2| = |d (f^[i] x) 2|) (hv : ∀ i, |fac i 1| = |d (f^[i] x) 1|) :
    SlopeComparisons f t line arc G ((P.chart D hl).params (C.trackingBounds B)) R x
      (fun n => ‖forward A' n (e 0 (axis 2))‖) (fun n => ‖forward A' n (e 0 (axis 1))‖) :=
  C.comparisons B (P.chart D hl) (P.products h hu hv) hcov hR hr

end

end LedrappierYoung.StrongArc
