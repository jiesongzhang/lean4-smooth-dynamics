import TheoremBBridge.SlopeTube

/-!
# Tracking with the intrinsic ball defined at a typical rate
-/

open Filter Set InvariantGraphs InvariantGraphs.DOscillation SmoothDynamics.GrowthTransport

namespace LedrappierYoung.StrongArc.ArcMap

variable {X Z : Type} [MetricSpace X] [MetricSpace Z] {f : X ≃ X} {x : X} {G : Set X}
    {arc : X → ℝ → X} {line : X → Z} {u v : X → ℝ} {U V : ℕ → ℝ}
    {τ t a R : ℝ}

variable (C : ArcMap f arc τ u) (D : BackwardBlock f v G)

def CoversAt (t : ℝ) (x : X) : Prop :=
  ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ → ∀ y ∈ leafBall f t r x,
    ∃ s : ℝ, |s| ≤ C.B * r ∧ arc x s = y

theorem tracking_at (P : Products f x u v U V) (ht : 0 < t) (hta : t < a)
    (hx : HasRate (fun n => pastProduct f u n x) a) (hcov : C.CoversAt t x)
    (hr : R ≤ C.r) (hR : 0 < R) :
    ∃ η, 0 < η ∧ η ≤ R ∧ Tracking f arc t G (C.trackingBounds D) R η x U V := by
  obtain ⟨δ, hδ, h⟩ := hcov
  have hd := one_pos.trans_le C.first_le
  refine ⟨min (min δ R) (C.r / (C.B * C.potential C.r)),
    lt_min (lt_min hδ hR) (div_pos C.hr hd), min_le_of_left_le (min_le_right _ _),
    fun n _ s hs => ⟨?_, (C.pull_dist P n hs hr).2⟩, ?_, D.ratio P⟩
  · have hsr := hs.le.trans hr
    rw [C.pull_arc _ _ hsr]
    refine C.mem_ball_at P.expanding ht hta hx (C.pull_small _ _ hsr)
      ((lt_div_iff₀ (P.fast_pos n)).mpr ?_)
    calc
      C.B * |C.pull x n s| * U n = C.B * (U n * |C.pull x n s|) := by ring
      _ ≤ C.B * (|s| * C.potential C.r) :=
        mul_le_mul_of_nonneg_left (C.pull_bounds P n hsr).1 C.pos.le
      _ = C.B * C.potential C.r * |s| := by ring
      _ ≤ C.factor * |s| := mul_le_mul_of_nonneg_right C.factor_bound (abs_nonneg _)
      _ < _ := mul_lt_mul_of_pos_left hs (one_pos.trans_le C.factor_one)
  · intro n _ r hr' hs y hy
    obtain ⟨hδ', hh⟩ := le_min_iff.mp hs
    have hrad := ((le_mul_of_one_le_right hr'.le (P.fast_one n)).trans hδ').trans
      (min_le_left _ _)
    obtain ⟨z, hz, he⟩ := h r hr' hrad y hy
    exact C.small_dist P n hz he hr' ((le_div_iff₀' hd).mp hh)

theorem comparisons_at (H : LocalSlopes f line u v) (P : Products f x u v U V)
    (ht : 0 < t) (hta : t < a) (hx : HasRate (fun n => pastProduct f u n x) a)
    (hcov : C.CoversAt t x) (hR : 0 < R) (hr : R ≤ C.radius H) :
    SlopeComparisons f t line arc G (H.params (C.trackingBounds D)) R x U V := by
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr
  obtain ⟨η, hη, hη', T⟩ := C.tracking_at D P ht hta hx hcov hr₁ hR
  have hp := zero_lt_one.trans_le C.factor_one
  exact H.comparisons P T hR hη ((le_div_iff₀' hp).mp hr₂)
    ((le_div_iff₀' hp).mp (hη'.trans hr₂))

end LedrappierYoung.StrongArc.ArcMap
