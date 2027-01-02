module

public import Mathlib

/-!
# Parametrizing a smooth oval by its support function

The two coordinate functions are H n + H' n'. On every full turn the
support plane in direction n(s) has a unique contact. The proof computes
the derivative of the projection and applies the real mean value theorem.
-/

@[expose] public section
noncomputable section
namespace Billiards.Support
open Real Set
open scoped ContDiff

def X (H : ℝ → ℝ) (t : ℝ) := H t * cos t - deriv H t * sin t
def Y (H : ℝ → ℝ) (t : ℝ) := H t * sin t + deriv H t * cos t
def rad (H : ℝ → ℝ) (t : ℝ) := H t + deriv (deriv H) t
def proj (H : ℝ → ℝ) (s t : ℝ) := cos s * X H t + sin s * Y H t

structure Regular (H : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ H
  periodic : Function.Periodic H (2*π)
  positive : ∀ t, 0 < rad H t

variable {H : ℝ → ℝ}

theorem contact (H : ℝ → ℝ) (s : ℝ) : proj H s s = H s := by
  unfold proj X Y
  linear_combination H s * Real.sin_sq_add_cos_sq s

namespace Regular
variable (h : Regular H)
include h

theorem smooth_deriv : ContDiff ℝ ∞ (deriv H) := by
  exact h.smooth.deriv'

theorem hasX (t : ℝ) : HasDerivAt (X H) (-(rad H t)*sin t) t := by
  have hd := ((h.smooth.differentiable (by simp)) t).hasDerivAt
  have hdd := ((h.smooth_deriv.differentiable (by simp)) t).hasDerivAt
  convert (hd.mul (Real.hasDerivAt_cos t)).sub (hdd.mul (Real.hasDerivAt_sin t)) using 1
  · rfl
  · unfold rad; ring

theorem hasY (t : ℝ) : HasDerivAt (Y H) (rad H t*cos t) t := by
  have hd := ((h.smooth.differentiable (by simp)) t).hasDerivAt
  have hdd := ((h.smooth_deriv.differentiable (by simp)) t).hasDerivAt
  convert (hd.mul (Real.hasDerivAt_sin t)).add (hdd.mul (Real.hasDerivAt_cos t)) using 1
  · rfl
  · unfold rad; ring

theorem speed (t : ℝ) : (deriv (X H) t)^2 + (deriv (Y H) t)^2 = (rad H t)^2 := by
  rw [(h.hasX t).deriv,(h.hasY t).deriv]
  linear_combination (rad H t)^2 * Real.sin_sq_add_cos_sq t

theorem hasProj (s t : ℝ) :
    HasDerivAt (proj H s) (rad H t * sin (s-t)) t := by
  convert ((h.hasX t).const_mul (cos s)).add ((h.hasY t).const_mul (sin s)) using 1
  · rfl
  · rw [Real.sin_sub]; ring

theorem shift (s t : ℝ) : proj H s (t+2*π) = proj H s t := by
  have he : deriv H (t+2*π) = deriv H t := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f : ℝ → ℝ ↦ deriv f t) (funext h.periodic)
  simp only [proj,X,Y,h.periodic t,he,Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem strict_right (s t : ℝ) (ha : s < t) (hb : t ≤ s+π) :
    proj H s t < H s := by
  have hc : Continuous (proj H s) := continuous_iff_continuousAt.mpr
    fun u ↦ (h.hasProj s u).continuousAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (proj H s)
    (fun u ↦ rad H u * sin (s-u)) ha hc.continuousOn (fun u _ ↦ h.hasProj s u)
  have hneg : sin (s-u) < 0 := by
    rw [← neg_sub,Real.sin_neg]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2]))
  have hn := mul_neg_of_pos_of_neg (h.positive u) hneg
  rw [he,contact] at hn
  have hlt := (div_lt_iff₀ (sub_pos.mpr ha)).mp hn
  rw [zero_mul] at hlt
  exact sub_neg.mp hlt

theorem strict_left (s t : ℝ) (ha : s-π ≤ t) (hb : t < s) :
    proj H s t < H s := by
  have hc : Continuous (proj H s) := continuous_iff_continuousAt.mpr
    fun u ↦ (h.hasProj s u).continuousAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (proj H s)
    (fun u ↦ rad H u * sin (s-u)) hb hc.continuousOn (fun u _ ↦ h.hasProj s u)
  have hpos := Real.sin_pos_of_pos_of_lt_pi (show 0 < s-u by linarith [hu.2])
    (by linarith [hu.1])
  have hn := mul_pos (h.positive u) hpos
  rw [he,contact] at hn
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hb)).mp hn)

theorem strict_turn (s t : ℝ) (ha : s < t) (hb : t < s+2*π) :
    proj H s t < H s := by
  rcases le_or_gt t (s+π) with h₁|h₁
  · exact h.strict_right s t ha h₁
  · have ht := h.strict_left s (t-2*π) (by linarith) (by linarith)
    rwa [← h.shift s (t-2*π), sub_add_cancel] at ht

theorem simple (s t : ℝ) (ha : s < t) (hb : t < s+2*π) :
    (X H s,Y H s) ≠ (X H t,Y H t) := by
  intro he
  have ha' := h.strict_turn s t ha hb
  have eq : proj H s t = proj H s s := by
    unfold proj
    rw [Prod.mk.inj he |>.1,Prod.mk.inj he |>.2]
  rw [eq,contact] at ha'
  exact lt_irrefl _ ha'

end Regular
end Billiards.Support
