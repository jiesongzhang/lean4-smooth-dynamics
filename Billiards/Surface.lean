module

public import Billiards.LineCurvature
public import Billiards.EntropyOval

/-!
# Smooth strictly convex level sets

Positivity of the second derivative along every affine line gives a strict
support inequality. At positive levels above an interior point this also
gives a nonzero gradient and hence a continuous outward unit normal.
-/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Set
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def along (F : E → ℝ) (p v : E) (t : ℝ) := F (p + t • v)

structure Positive (F : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  second : ∀ p v : E, v ≠ 0 → ∀ t, 0 < deriv (deriv (along F p v)) t

namespace Positive
variable {F G : E → ℝ}

theorem along_smooth (h : Positive F) (p v : E) : ContDiff ℝ ∞ (along F p v) :=
  h.smooth.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

theorem mix {r : ℝ} (hr : 0 < r) (h : Positive F) (k : Positive G) :
    Positive (fun p ↦ smoothMax r (F p) (G p)) where
  smooth := k.smooth.add ((soft_smooth r).comp (h.smooth.sub k.smooth))
  second p v hv t := mixed_pos hr (h.along_smooth p v) (k.along_smooth p v) t
    (h.second p v hv t) (k.second p v hv t)

theorem strict_support (h : Positive F) {p q : E} (hne : q ≠ p) :
    fderiv ℝ F p (q-p) < F q - F p := by
  let v := q-p
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hs := h.along_smooth p v
  have hd (t : ℝ) := (hs.differentiable (by simp) t).hasDerivAt
  have hm := strictMono_of_deriv_pos (h.second p v hv)
  obtain ⟨u,hu,he⟩ := variation hd zero_lt_one
  have h₁ : along F p v 1 = F q := by simp [along,v]
  have h₀ : along F p v 0 = F p := by simp [along]
  rw [h₁,h₀,sub_zero,mul_one] at he
  have ha : HasDerivAt (fun t : ℝ ↦ p+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have hh := ((h.smooth.differentiable (by simp) (p+(0:ℝ) • v)).hasFDerivAt).comp_hasDerivAt 0 ha
  have eq : deriv (along F p v) 0 = fderiv ℝ F p v := by
    unfold along
    simpa only [Function.comp_def,zero_smul,add_zero] using hh.deriv
  rw [he,← show deriv (along F p v) 0 = fderiv ℝ F p (q-p) from eq]
  exact hm hu.1

end Positive
end Billiards.Rounding
