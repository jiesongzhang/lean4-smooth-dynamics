import TheoremBBridge.SlopeProducts
import PesinBridge.DProjectiveChart

/-!
# Center directions in a moving affine chart

The projective chord is the shorter of the distances to the two unit
representatives. Hence the comparison does not require an orientation
or any continuity of the chosen signs.
-/

open Filter Set InvariantGraphs.CenterProjective InvariantGraphs.ExampleVertical
open InvariantGraphs.ExampleProjective

namespace LedrappierYoung.StrongArc

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : Type} {E : X → H ≃L[ℝ] W}

/-- Distance of unoriented unit directions in a fixed trivialization. -/
def chord (u v : W) : ℝ := min ‖v - u‖ ‖v + u‖

private theorem chord_aux (u v : W) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {z : ℝ} (hz : 0 ≤ z) : ‖v - u‖ ≤ 2 * ‖v - z • u‖ := by
  have h : ‖z • u - u‖ ≤ ‖v - z • u‖ := by
    have hb := abs_norm_sub_norm_le v (z • u)
    rw [norm_smul, hu, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hz, abs_sub_comm] at hb
    rw [show z • u - u = (z-1) • u by rw [sub_smul, one_smul], norm_smul, hu, mul_one, Real.norm_eq_abs]
    exact hb
  rw [two_mul]
  have ht := dist_triangle v (z • u) u
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add le_rfl h)

/-- The coefficient of the approximating vector may have either sign. -/
theorem chord_le (u v : W) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (z : ℝ) :
    chord u v ≤ 2 * ‖v - z • u‖ := by
  rcases le_total 0 z with hz | hz
  · exact (min_le_left _ _).trans (chord_aux u v hu hv hz)
  · have h := chord_aux (-u) v (by rwa [norm_neg]) hv (neg_nonneg.mpr hz)
    rw [sub_neg_eq_add, neg_smul, smul_neg, neg_neg] at h
    exact (min_le_right _ _).trans h

/-- Only uniform conditioning and unit columns are needed. -/
structure Axes (E : X → H ≃L[ℝ] W) where
  K : ℝ
  hK : 1 ≤ K
  unit : ∀ x i, ‖E x (axis i)‖ = 1
  bound : ∀ x w, ‖E x w‖ ≤ K * ‖w‖
  inv : ∀ x w, ‖(E x).symm w‖ ≤ K * ‖w‖

def coordinates (E : X → H ≃L[ℝ] W) (x y : X) : H := (E x).symm (E y (axis 1))

def slowSlope (E : X → H ≃L[ℝ] W) (x y : X) : ℝ :=
  (coordinates E x y).1.1 / (coordinates E x y).2

def fastSlope (E : X → H ≃L[ℝ] W) (x y : X) : ℝ :=
  (coordinates E x y).1.2 / (coordinates E x y).2

def centerChord (E : X → H ≃L[ℝ] W) (x y : X) : ℝ := chord (E x (axis 1)) (E y (axis 1))

namespace Axes

theorem positive (A : Axes E) : 0 < A.K := one_pos.trans_le A.hK

theorem components (w : H) : |w.1.1| ≤ ‖w‖ ∧ |w.1.2| ≤ ‖w‖ ∧ |w.2| ≤ ‖w‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs]
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩

theorem coordinate_bound (A : Axes E) (x y : X) :
    ‖coordinates E x y‖ ≤ A.K := by
  simpa only [coordinates, A.unit, mul_one] using A.inv x (E y (axis 1))

theorem off_center (A : Axes E) (x y : X) :
    ‖(coordinates E x y).1‖ ≤ A.K * centerChord E x y ∧
      1 - |(coordinates E x y).2| ≤ A.K * centerChord E x y := by
  let p := coordinates E x y
  have hs := A.inv x (E y (axis 1) - E x (axis 1))
  have ha := A.inv x (E y (axis 1) + E x (axis 1))
  rw [map_sub, ContinuousLinearEquiv.symm_apply_apply] at hs
  rw [map_add, ContinuousLinearEquiv.symm_apply_apply] at ha
  change ‖p - axis 1‖ ≤ _ at hs
  change ‖p + axis 1‖ ≤ _ at ha
  rw [Prod.norm_def] at hs ha
  simp only [axis, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Real.norm_eq_abs,
    show ((0 : ℝ), (0 : ℝ)) = (0 : V) from rfl, sub_zero, add_zero] at hs ha
  have hb := max_le_iff.mp hs
  have hc := max_le_iff.mp ha
  rw [centerChord, chord, mul_min_of_nonneg _ _ A.positive.le]
  refine ⟨le_min hb.1 hc.1, le_min (le_trans ?_ hb.2) (le_trans ?_ hc.2)⟩
  · exact (sub_le_iff_le_add'.mpr (by
      simpa only [sub_sub_cancel, abs_one] using abs_sub p.2 (p.2 - 1)))
  · exact (sub_le_iff_le_add.mpr (by
      simpa only [add_sub_cancel_left, abs_one] using abs_sub (p.2 + 1) p.2))

theorem local_bounds (A : Axes E) {x y : X} (h : A.K * centerChord E x y ≤ 1/2) :
    1/2 ≤ |(coordinates E x y).2| ∧
    |slowSlope E x y| ≤ 2 * A.K * centerChord E x y ∧
    |fastSlope E x y| ≤ 2 * A.K * centerChord E x y := by
  obtain ⟨hl, hz⟩ := A.off_center x y
  have hz' : 1/2 ≤ |(coordinates E x y).2| := by linarith
  refine ⟨hz', ?_⟩
  have hd := mul_nonneg A.positive.le (show 0 ≤ centerChord E x y from
    le_min (norm_nonneg _) (norm_nonneg _))
  have hb (a : ℝ) (ha : |a| ≤ ‖(coordinates E x y).1‖) :
      |a / (coordinates E x y).2| ≤ 2 * A.K * centerChord E x y := by
    rw [abs_div, div_le_iff₀ (by linarith only [hz'] : 0 < |(coordinates E x y).2|)]
    refine (ha.trans hl).trans ?_
    rw [mul_assoc 2]
    nlinarith only [hz', hd]
  exact ⟨hb _ (by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _),
    hb _ (by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _)⟩

theorem chord_upper (A : Axes E) {x y : X} (hz : (coordinates E x y).2 ≠ 0) :
    centerChord E x y ≤ 2 * A.K * A.K * (|slowSlope E x y| + |fastSlope E x y|) := by
  let p := coordinates E x y
  have he : E y (axis 1) - p.2 • E x (axis 1) = E x (p.1, 0) := by
    have h : p - p.2 • axis 1 = (p.1, 0) := by ext <;> simp [axis]
    rw [← h, map_sub, map_smul]
    exact congrArg (· - p.2 • E x (axis 1)) ((E x).apply_symm_apply _).symm
  have hu := chord_le _ _ (A.unit x 1) (A.unit y 1) p.2
  rw [he] at hu
  have h1 : |p.2| ≤ A.K := (components p).2.2.trans (A.coordinate_bound x y)
  have h2 : ‖((p.1, 0) : H)‖ ≤ A.K * (|slowSlope E x y| + |fastSlope E x y|) := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Prod.norm_def,
      Real.norm_eq_abs, Real.norm_eq_abs]
    refine (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans ?_
    have hh (v : ℝ) : |v| = |p.2| * |v / p.2| := by
      rw [← abs_mul, mul_div_cancel₀ _ hz]
    rw [hh p.1.1, hh p.1.2, ← mul_add]
    exact mul_le_mul_of_nonneg_right h1 (add_nonneg (abs_nonneg _) (abs_nonneg _))
  refine hu.trans ((mul_le_mul_of_nonneg_left (A.bound x _) zero_le_two).trans ?_)
  rw [mul_assoc (2 * A.K), mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 A.positive.le) zero_le_two

end Axes

end

end LedrappierYoung.StrongArc
