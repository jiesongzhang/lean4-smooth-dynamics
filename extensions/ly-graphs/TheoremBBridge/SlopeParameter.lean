import TheoremBBridge.SlopeArc
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Distortion from a single differentiable inverse coordinate

For a unit-speed strong arc the absolute derivative of the inverse
parameter is the reciprocal fast expansion. No orientation convention
is imposed. The mean value theorem handles both signs of the displacement.
-/

open Set Filter

namespace LedrappierYoung.StrongArc

private theorem secant_pos {r : ℝ} {g : ℝ → ℝ}
    (hd : ∀ a, |a| ≤ r → DifferentiableAt ℝ g a)
    {s z : ℝ} (hs : |s| ≤ r) (hz : |z| ≤ r) (hlt : s < z) :
    ∃ c, |c| ≤ max |s| |z| ∧ dist (g s) (g z) = |deriv g c| * dist s z := by
  have hc (c : ℝ) (h : c ∈ Icc s z) : |c| ≤ max |s| |z| := abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans h.1),
     h.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hd' (c : ℝ) (h : c ∈ Icc s z) := hd c ((hc c h).trans (max_le hs hz))
  obtain ⟨c, h, he⟩ := exists_deriv_eq_slope g hlt
    (fun c h => (hd' c h).continuousAt.continuousWithinAt)
    (fun c h => (hd' c (Ioo_subset_Icc_self h)).differentiableWithinAt)
  refine ⟨c, hc _ (Ioo_subset_Icc_self h), ?_⟩
  rw [dist_comm, Real.dist_eq, dist_comm, Real.dist_eq, ← abs_mul,
    (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he]

private theorem secant {r : ℝ} {g : ℝ → ℝ}
    (hd : ∀ a, |a| ≤ r → DifferentiableAt ℝ g a)
    {s z : ℝ} (hs : |s| ≤ r) (hz : |z| ≤ r) :
    ∃ c, |c| ≤ max |s| |z| ∧ dist (g s) (g z) = |deriv g c| * dist s z := by
  rcases lt_trichotomy s z with h | rfl | h
  · exact secant_pos hd hs hz h
  · exact ⟨s, le_max_left _ _, by simp⟩
  · obtain ⟨c, hc, he⟩ := secant_pos hd hz hs h
    rw [max_comm] at hc
    rw [dist_comm, dist_comm z] at he
    exact ⟨c, hc, he⟩

private theorem expansion_comparison {a b e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : |Real.log a - Real.log b| ≤ e) :
    a ≤ Real.exp e * b ∧ b ≤ Real.exp e * a := by
  rw [← Real.log_le_log_iff ha (mul_pos (Real.exp_pos _) hb),
    ← Real.log_le_log_iff hb (mul_pos (Real.exp_pos _) ha),
    Real.log_mul (Real.exp_pos _).ne' hb.ne', Real.log_mul (Real.exp_pos _).ne' ha.ne',
    Real.log_exp]
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  constructor <;> linarith

variable {X : Type} [MetricSpace X] {f : X ≃ X} {arc : X → ℝ → X} {t : ℝ} {u : X → ℝ}

/-- Geometric data for a local inverse map in strong-arc parameters. -/
structure ArcParameter (f : X ≃ X) (arc : X → ℝ → X) where
  r : ℝ
  B : ℝ
  hr : 0 < r
  hB : 1 ≤ B
  origin : ∀ x, arc x 0 = x
  embedded : ∀ x, InjOn (arc x) (Icc (-r) r)
  lip : ∀ x s z, |s| ≤ r → |z| ≤ r → dist (arc x s) (arc x z) ≤ B * dist s z
  back : X → ℝ → ℝ
  zero : ∀ x, back x 0 = 0
  inverse : ∀ x s, |s| ≤ r → f.symm (arc x s) = arc (f.symm x) (back x s)
  diff : ∀ x s, |s| ≤ r → DifferentiableAt ℝ (back x) s

namespace ArcParameter

variable (C : ArcParameter f arc)

theorem contract (hu : ∀ x, Real.exp t ≤ u x)
    (hder : ∀ x s, |s| ≤ C.r → |deriv (C.back x) s| * u (f.symm (arc x s)) = 1)
    (x : X) (s z : ℝ) (hs : |s| ≤ C.r) (hz : |z| ≤ C.r) :
    dist (C.back x s) (C.back x z) ≤ Real.exp (-t) * dist s z := by
  obtain ⟨c, hc, he⟩ := secant (C.diff x) hs hz
  have hc' := hc.trans (max_le hs hz)
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (hu _) (abs_nonneg _)).trans_eq (hder x c hc')

/-- The assumptions on the modulus and derivative apply only on the
short arc interval. -/
noncomputable def toArcMap (ht : 0 < t) (hu : ∀ x, Real.exp t ≤ u x)
    (hder : ∀ x s, |s| ≤ C.r → |deriv (C.back x) s| * u (f.symm (arc x s)) = 1)
    {H : ℝ} (hH : 0 ≤ H)
    (hlog : ∀ x s, |s| ≤ C.r →
      |Real.log (u (f.symm x)) - Real.log (u (f.symm (arc x s)))| ≤ H * |s|) :
    ArcMap f arc t u := by
  refine ⟨C.r, C.B, H, C.hr, C.hB, hH, ht, C.origin, C.embedded, C.lip,
    C.back, C.zero, C.inverse, ?_, ?_⟩
  · exact C.contract hu hder
  · intro x s hs
    obtain ⟨c, hc, he⟩ := secant (C.diff x) hs (z := 0) (by simpa using C.hr.le)
    rw [abs_zero, max_eq_left (abs_nonneg _)] at hc
    rw [C.zero, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero] at he
    have hc' := hc.trans hs
    have hp (y : X) : 0 < u y := (Real.exp_pos _).trans_le (hu _)
    have hb := (hlog x c hc').trans (mul_le_mul_of_nonneg_left hc hH)
    obtain ⟨h₁, h₂⟩ := expansion_comparison (hp _) (hp _) hb
    have haux : u (f.symm (arc x c)) * |C.back x s| = |s| := by
      rw [he, ← mul_assoc, mul_comm (u _), hder x c hc', one_mul]
    constructor
    · exact (mul_le_mul_of_nonneg_right h₁ (abs_nonneg (C.back x s))).trans_eq
        (by rw [mul_assoc, haux])
    · exact haux.symm.trans_le ((mul_le_mul_of_nonneg_right h₂ (abs_nonneg (C.back x s))).trans_eq
        (mul_assoc _ _ _))

end ArcParameter

end LedrappierYoung.StrongArc
