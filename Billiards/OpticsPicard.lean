module

public import Billiards.OpticsSides

@[expose] public section

/-!
# Local existence for the two side graphs

Horizontal coordinates and heights are ordered pairs, with the supremum
norm. A slope operator F reads a pair of horizontal coordinates and a pair
of heights. We use an interval strictly larger than both enlarged beams.
This file proves existence from quantitative hypotheses on F. The actual
slope operators obtained from the mirrors are treated separately.
-/

noncomputable section

open Metric Set
open scoped NNReal

namespace Billiards.Optics

abbrev Pair := ℝ × ℝ

def centers : Pair := (-1,1)

def box (x y : Pair) : Prop :=
  ‖x - centers‖ ≤ (1:ℝ)/128 ∧ ‖y‖ ≤ (1:ℝ)/128

/-- A prescribed slope on a fixed neighborhood of the central endpoints.
Outside it we only require the global bound, obtained by extension by zero. -/
structure Controlled (F : Pair → Pair → Pair) : Prop where
  bound : ∀ x y, ‖F x y‖ ≤ 1
  lip : ∀ x y u v, box x y → box u v →
    ‖F x y - F u v‖ ≤ 20 * (‖x-u‖ + ‖y-v‖)

/-- Height offsets, beam widths and initial horizontal coordinates. -/
structure Window where
  a : Pair
  b : Pair
  x₀ : Pair
  offsets : ‖a‖ ≤ (1:ℝ)/1024
  widths : ‖b‖ ≤ (1:ℝ)/1024
  initial : ‖x₀ - centers‖ ≤ (1:ℝ)/256

namespace Window

variable (v : Window)

def height (t : ℝ) : Pair := v.a + t • v.b

def rhs (F : Pair → Pair → Pair) (t : ℝ) (x : Pair) : Pair := v.b * F x (v.height t)

theorem in_box {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 2)
    {x : Pair} (hx : x ∈ closedBall v.x₀ ((1:ℝ)/256)) : box x (v.height t) := by
  rw [mem_closedBall, dist_eq_norm] at hx
  have hu : |t| ≤ 2 := abs_le.mpr ht
  constructor
  · linarith [norm_sub_le_norm_sub_add_norm_sub x v.x₀ centers, v.initial]
  · unfold height
    have h := norm_add_le v.a (t • v.b)
    rw [norm_smul, Real.norm_eq_abs] at h
    linarith [v.offsets, mul_le_mul hu v.widths (norm_nonneg _) (by norm_num)]

theorem height_diff (t s : ℝ) : ‖v.height t - v.height s‖ ≤ ‖t-s‖ := by
  rw [height, height, add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [v.widths])

variable {F : Pair → Pair → Pair}

theorem rhs_bound (hF : Controlled F) (t : ℝ) (x : Pair) :
    ‖v.rhs F t x‖ ≤ (1:ℝ)/1024 := by
  exact (norm_mul_le v.b (F x (v.height t))).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hF.bound _ _)).trans v.widths)

theorem rhs_diff (hF : Controlled F)
    {t s : ℝ} (ht : t ∈ Icc (-2:ℝ) 2) (hs : s ∈ Icc (-2:ℝ) 2)
    {x u : Pair} (hx : x ∈ closedBall v.x₀ ((1:ℝ)/256))
    (hu : u ∈ closedBall v.x₀ ((1:ℝ)/256)) :
    ‖v.rhs F t x - v.rhs F s u‖ ≤ ‖x-u‖ + ‖t-s‖ := by
  rw [rhs, rhs, ← mul_sub]
  have h := hF.lip _ _ _ _ (v.in_box ht hx) (v.in_box hs hu)
  calc
    _ ≤ ‖v.b‖ * ‖F x (v.height t) - F u (v.height s)‖ := norm_mul_le _ _
    _ ≤ (1:ℝ)/1024 * (20 * (‖x-u‖ + ‖v.height t - v.height s‖)) :=
      mul_le_mul v.widths h (norm_nonneg _) (by norm_num)
    _ ≤ _ := by linarith [v.height_diff t s, norm_nonneg (x-u), norm_nonneg (t-s)]

def startTime : Icc (-2:ℝ) 2 := ⟨0, by constructor <;> norm_num⟩

theorem picard (hF : Controlled F) :
    IsPicardLindelof (v.rhs F) startTime v.x₀
      ((1:ℝ≥0)/256) 0 ((1:ℝ≥0)/1024) 1 := by
  constructor
  · intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x hx u hu => ?_
    have hx' : x ∈ closedBall v.x₀ ((1:ℝ)/256) := by simpa using hx
    have hu' : u ∈ closedBall v.x₀ ((1:ℝ)/256) := by simpa using hu
    simpa [dist_eq_norm] using v.rhs_diff hF ht ht hx' hu'
  · intro x hx
    have hx' : x ∈ closedBall v.x₀ ((1:ℝ)/256) := by simpa using hx
    have h : LipschitzOnWith 1 (fun t => v.rhs F t x) (Icc (-2:ℝ) 2) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
      simpa [dist_eq_norm] using v.rhs_diff hF ht hs hx' hx'
    exact h.continuousOn
  · intro t _ x _
    simpa using v.rhs_bound hF t x
  · norm_num [startTime]

/-- A solution over the entire enlarged parameter interval. -/
structure Solution (F : Pair → Pair → Pair) (α : ℝ → Pair) : Prop where
  initial : α 0 = v.x₀
  range : ∀ t ∈ Ioo (-2:ℝ) 2, box (α t) (v.height t)
  ode : ∀ t ∈ Ioo (-2:ℝ) 2, HasDerivAt α (v.rhs F t (α t)) t

theorem exists_solution (hF : Controlled F) : ∃ α : ℝ → Pair, v.Solution F α := by
  obtain ⟨α,h0,hd⟩ := (v.picard hF).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change α 0 = v.x₀ at h0
  have hder : ∀ t ∈ Ioo (-2:ℝ) 2, HasDerivAt α (v.rhs F t (α t)) t :=
    fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨α, h0, ?_, hder⟩
  intro t ht
  have hD : ∀ s ∈ Ioo (-2:ℝ) 2, DifferentiableAt ℝ α s :=
    fun s hs => (hder s hs).differentiableAt
  have hB : ∀ s ∈ Ioo (-2:ℝ) 2, ‖deriv α s‖ ≤ (1:ℝ)/1024 := by
    intro s hs
    rw [(hder s hs).deriv]
    exact v.rhs_bound hF s (α s)
  have hM := (convex_Ioo (-2:ℝ) 2).norm_image_sub_le_of_norm_deriv_le hD hB
    (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num) ht
  rw [h0, sub_zero, Real.norm_eq_abs] at hM
  apply v.in_box (Ioo_subset_Icc_self ht)
  rw [mem_closedBall, dist_eq_norm]
  linarith [show |t| ≤ 2 from abs_le.mpr (Ioo_subset_Icc_self ht)]

variable {v : Window} {α : ℝ → Pair}

theorem Solution.left (h : v.Solution F α) {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2)
    (hr : v.b.1 ≠ 0) :
    HasDerivAt (physical (fun u => (α u).1) v.a.1 v.b.1)
      (F (α t) (v.height t)).1 (v.a.1 + v.b.1*t) := by
  apply physical_derivative _ hr
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h.ode t ht)

theorem Solution.right (h : v.Solution F α) {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2)
    (hs : v.b.2 ≠ 0) :
    HasDerivAt (physical (fun u => (α u).2) v.a.2 v.b.2)
      (F (α t) (v.height t)).2 (v.a.2 + v.b.2*t) := by
  apply physical_derivative _ hs
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h.ode t ht)

end Window

end Billiards.Optics
