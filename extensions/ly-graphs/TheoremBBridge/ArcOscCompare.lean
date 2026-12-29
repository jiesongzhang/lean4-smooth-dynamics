import TheoremBBridge.ArcAngle
import TheoremBBridge.ArcLog

/-!
# Oscillation under a change of distance

Compare the two suprema directly, without assuming that either is
attained. The empty-set case also covers arbitrary observation sets.
-/

open Filter MeasureTheory Set
open InvariantGraphs.DOscillation
open scoped Topology

namespace LedrappierYoung.Vertical

variable {X : Type} {B : X → ℝ → Set X} {u v : X → X → ℝ}

/-- Transfer pointwise distortion bounds to oscillation over any family of sets. -/
theorem compare_osc {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x y, 0 ≤ u x y ∧ u x y ≤ 2 ∧ u x y ≤ v x y ∧ v x y ≤ K * u x y)
    (x : X) (r : ℝ) :
    0 ≤ angleOsc B u x r ∧ angleOsc B u x r ≤ angleOsc B v x r ∧
    angleOsc B v x r ≤ K * angleOsc B u x r := by
  unfold angleOsc
  rcases (B x r).eq_empty_or_nonempty with he | he
  · simp [he,Real.sSup_empty]
  have hu : BddAbove (u x '' B x r) := by
    refine ⟨2,?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact (h x y).2.1
  have hv : BddAbove (v x '' B x r) := by
    refine ⟨K*2,?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact (h x y).2.2.2.trans (mul_le_mul_of_nonneg_left (h x y).2.1 hK)
  refine ⟨?_,csSup_le (he.image _) ?_,csSup_le (he.image _) ?_⟩
  · obtain ⟨y,hy⟩ := he
    exact (h x y).1.trans (le_csSup hu (mem_image_of_mem _ hy))
  · rintro _ ⟨y,hy,rfl⟩
    exact (h x y).2.2.1.trans (le_csSup hv (mem_image_of_mem _ hy))
  rintro _ ⟨y,hy,rfl⟩
  exact (h x y).2.2.2.trans (mul_le_mul_of_nonneg_left
    (le_csSup hu (mem_image_of_mem _ hy)) hK)

end LedrappierYoung.Vertical
