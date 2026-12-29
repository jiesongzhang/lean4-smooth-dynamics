import TheoremBBridge.ExamplePatch
import PesinBridge.ExampleGraphs

/-!
# Ambient oscillation in the two-rate example

The projective distance is global. We transport both power estimates
on the compact graph, using the same expanding-line parametrization.
-/

open Manifold Set Filter Topology Real
open scoped Topology ContDiff
open InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective InvariantGraphs.ExampleVertical

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {F : X × Plane ≃ₜ X × Plane} {g : X → X × Plane}

private theorem max_bound {B s t d : ℝ} (h : 1 ≤ B) (hs : 0 ≤ s) (ht : t ≤ B * d) :
    max s t ≤ B * max s d := by
  have h₀ : 0 ≤ B := zero_le_one.trans h
  exact max_le ((le_mul_of_one_le_left hs h).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) h₀))
    (ht.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) h₀))

theorem chart_comparison (h : GraphProperties F g a b c) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x y,
      dist (chartPoint (g x)) (chartPoint (g y)) ≤ B * dist (g x) (g y) ∧
      dist (g x) (g y) ≤ B * dist (chartPoint (g x)) (chartPoint (g y)) := by
  obtain ⟨K,hK,hg⟩ := h.compact_chart
  obtain ⟨B,hB,hp⟩ := compact_patch hK
  refine ⟨B,hB,fun x y => ?_⟩
  obtain ⟨h₁,h₂⟩ := hp _ (hg x) _ (hg y)
  simp only [chartPoint, Prod.dist_eq]
  exact ⟨max_bound hB (le_max_of_le_left dist_nonneg) h₁, max_bound hB (le_max_of_le_left dist_nonneg) h₂⟩

theorem chart_continuous (h : GraphProperties F g a b c) :
    Continuous (chartPoint ∘ g) := by
  obtain ⟨K,_,hg⟩ := h.compact_chart
  exact h.continuous.fst.prodMk (continuousOn_coords.comp_continuous h.continuous.snd
    (fun x => image_subset_range _ _ (hg x)))

/-- The radius is in the unstable coordinate of the original example. -/
def ambientOsc (g : X → X × Plane) (x : X) (r : ℝ) : ℝ :=
  ⨆ t : {t : ℝ // |t| < r}, dist (g (E t x)) (g x)

theorem ambient_bounded {Y : Type} [MetricSpace Y] {u : X → Y} (hu : Continuous u)
    (x : X) (r : ℝ) :
    BddAbove (range (fun t : {t : ℝ // |t| < r} => dist (u (E t x)) (u x))) := by
  have hb := isCompact_univ.bddAbove_image (hu.dist (continuous_const (y := u x))).continuousOn
  exact hb.mono (by rintro _ ⟨t,rfl⟩; exact ⟨E t x, mem_univ _, rfl⟩)

theorem ambient_bounds (h : GraphProperties F g a b c) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 →
      K * r ^ exponent c ≤ ambientOsc g x r ∧ ambientOsc g x r ≤ C * r ^ exponent c := by
  obtain ⟨K,C,hK,hC,hh⟩ := h.powers
  obtain ⟨B,hB,hg⟩ := chart_comparison h
  have hb := zero_lt_one.trans_le hB
  refine ⟨K / B, B * C, div_pos hK hb, mul_pos hb hC, ?_⟩
  intro x r hr hr'
  let T := {t : ℝ // |t| < r}
  let : Nonempty T := ⟨0,by simpa using hr⟩
  obtain ⟨hl,hu⟩ := hh x r hr hr'
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hb, mul_comm (ambientOsc g x r)]
    refine hl.trans (ciSup_le fun t : T => ?_)
    exact (hg (E t x) x).1.trans
      (mul_le_mul_of_nonneg_left (le_ciSup (ambient_bounded h.continuous x r) t) hb.le)
  rw [mul_assoc]
  refine ciSup_le fun t : T => ?_
  exact (hg (E t x) x).2.trans (mul_le_mul_of_nonneg_left
    ((le_ciSup (ambient_bounded (chart_continuous h) x r) t).trans hu) hb.le)

theorem ambient_limit (h : GraphProperties F g a b c) (x : X) :
    Tendsto (fun r => log (ambientOsc g x r) / log r) (𝓝[>] 0) (𝓝 (exponent c)) := by
  obtain ⟨_,_,hK,hC,he⟩ := ambient_bounds h
  exact log_limit_of_power_sandwich hK hC (he x)

end
end LedrappierYoung.CatModel
