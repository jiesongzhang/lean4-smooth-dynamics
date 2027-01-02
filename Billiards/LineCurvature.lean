module

public import Billiards.Rounding

/-!
# Positive second derivatives along affine lines

For the regularized maximum the second derivative is a convex combination
of the old second derivatives plus a nonnegative multiple of a square.
Exponentiating a one-variable graph inequality gives positive curvature
in every direction, including the transverse direction of the graph.
-/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Real
open scoped ContDiff

theorem mixed_second {r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    deriv (deriv (fun t ↦ smoothMax r (f t) (g t))) x =
      deriv (deriv g) x + (deriv (weight r) (f x - g x) * (deriv f x - deriv g x)^2 +
        weight r (f x - g x) * (deriv (deriv f) x - deriv (deriv g) x)) := by
  have ha (t : ℝ) := (hf.differentiable (by simp) t).hasDerivAt
  have hb (t : ℝ) := (hg.differentiable (by simp) t).hasDerivAt
  have hc (t : ℝ) := ((show ContDiff ℝ ∞ (deriv f) from hf.deriv').differentiable (by simp) t).hasDerivAt
  have hd (t : ℝ) := ((show ContDiff ℝ ∞ (deriv g) from hg.deriv').differentiable (by simp) t).hasDerivAt
  have e : deriv (fun t ↦ smoothMax r (f t) (g t)) =
      fun t ↦ deriv g t + weight r (f t - g t) * (deriv f t - deriv g t) := by
    funext t
    exact ((hb t).add ((soft_deriv hr _).comp t ((ha t).sub (hb t)))).deriv
  have hw := ((weight_smooth r).differentiable (by simp) (f x - g x)).hasDerivAt
  have h := (hd x).add ((hw.comp x ((ha x).sub (hb x))).mul ((hc x).sub (hd x)))
  rw [e]
  exact h.deriv.trans (by simp only [Pi.sub_apply,Function.comp_apply]; ring)

theorem mixed_pos {r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ)
    (h₁ : 0 < deriv (deriv f) x) (h₂ : 0 < deriv (deriv g) x) :
    0 < deriv (deriv (fun t ↦ smoothMax r (f t) (g t))) x := by
  rw [mixed_second hr hf hg]
  have hw := weight_range r (f x - g x)
  have hm : 0 ≤ deriv (weight r) (f x - g x) := (weight_mono hr).deriv_nonneg
  have he := mul_nonneg hm (sq_nonneg (deriv f x - deriv g x))
  rcases hw.1.eq_or_lt with e|e
  · rw [← e]; linarith
  · nlinarith [mul_pos e h₁,mul_nonneg (sub_nonneg.mpr hw.2) h₂.le]

def graphLine (g : ℝ → ℝ) (a b c d t : ℝ) :=
  exp (g (a + t*b) + (c + t*d))

theorem graph_second {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a b c d x : ℝ) :
    deriv (deriv (graphLine g a b c d)) x = graphLine g a b c d x *
      ((deriv g (a+x*b)*b + d)^2 + deriv (deriv g) (a+x*b) * b^2) := by
  let u (t : ℝ) := a+t*b
  have hu (t : ℝ) : HasDerivAt u b t := by
    simpa [u] using (((hasDerivAt_id' t).mul_const b).const_add a)
  have hv (t : ℝ) : HasDerivAt (fun y ↦ c+y*d) d t := by
    simpa using (((hasDerivAt_id' t).mul_const d).const_add c)
  have hd (t : ℝ) := (hg.differentiable (by simp) (u t)).hasDerivAt.comp t (hu t)
  have he (t : ℝ) : HasDerivAt (graphLine g a b c d)
      (graphLine g a b c d t * (deriv g (u t)*b + d)) t :=
    ((hd t).add (hv t)).exp
  have eq := funext fun t ↦ (he t).deriv
  rw [eq]
  have hh := ((show ContDiff ℝ ∞ (deriv g) from hg.deriv').differentiable (by simp) (u x)).hasDerivAt.comp x (hu x)
  exact ((he x).mul ((hh.mul_const b).add_const d)).deriv.trans (by simp only [Function.comp_apply,u]; ring)

theorem graph_pos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h : ∀ y, 0 < deriv (deriv g) y)
    (a b c d x : ℝ) (hn : b ≠ 0 ∨ d ≠ 0) :
    0 < deriv (deriv (graphLine g a b c d)) x := by
  rw [graph_second hg]
  apply mul_pos (exp_pos _)
  by_cases hb : b = 0
  · have hd := hn.resolve_left (not_not.mpr hb)
    simpa [hb] using sq_pos_of_ne_zero hd
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (h _) (sq_pos_of_ne_zero hb))

end Billiards.Rounding
