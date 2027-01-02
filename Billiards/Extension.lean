module

public import Billiards.Clamp
public import Billiards.Walls

/-!
# Extending a strictly convex optical arc

Clamp the argument of the slope, add a small positive linear derivative
outside the plateau, then integrate once. This procedure also applies to
the circular caps and retains the original graph on the prescribed arc.
-/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Set
open scoped ContDiff Topology

def collar {δ : ℝ} (hδ : 0 < δ) : Collar := ⟨δ,2*δ,hδ,by linarith⟩

structure Arc (J : Collar) (g : ℝ → ℝ) : Prop where
  smooth : ∀ t, |t| ≤ J.b → ContDiffAt ℝ ∞ g t
  curvature : ∀ t, |t| ≤ J.b → 0 < deriv (deriv g) t
  slope : ∀ t, |t| ≤ J.b → |deriv g t| ≤ 2/3
  center : |g 0 + 1| ≤ 1/50

def velocity (J : Collar) (g : ℝ → ℝ) (t : ℝ) :=
  deriv g (J.clip t) + (t-J.clip t)/32

def extendGraph (J : Collar) (g : ℝ → ℝ) (t : ℝ) :=
  g 0 + primitive (velocity J g) t

namespace Arc
variable {J : Collar} {g : ℝ → ℝ} (h : Arc J g)
include h

theorem velocity_smooth : ContDiff ℝ ∞ (velocity J g) := by
  have ha : ContDiff ℝ ∞ (deriv g ∘ J.clip) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (show ContDiffAt ℝ ∞ (deriv g) (J.clip t) from (h.smooth _ (J.clip_range t)).derivWithin le_rfl).comp t J.clip_smooth.contDiffAt
  exact ha.add ((contDiff_id.sub J.clip_smooth).div_const _)

theorem extended_smooth : ContDiff ℝ ∞ (extendGraph J g) :=
  contDiff_const.add (primitive_smooth h.velocity_smooth)

theorem extended_deriv (t : ℝ) : HasDerivAt (extendGraph J g) (velocity J g t) t :=
  (primitive_deriv h.velocity_smooth.continuous _).const_add _

theorem extended_second (t : ℝ) : 0 < deriv (deriv (extendGraph J g)) t := by
  have hd := ((show ContDiffAt ℝ ∞ (deriv g) (J.clip t) from (h.smooth _ (J.clip_range t)).derivWithin le_rfl).differentiableAt (by simp)).hasDerivAt
  have hs := J.clip_deriv t
  have hv : HasDerivAt (velocity J g)
      (deriv (deriv g) (J.clip t) * J.cut t + (1-J.cut t)/32) t :=
    (hd.comp t hs).add (((hasDerivAt_id' t).sub hs).div_const _)
  rw [show deriv (extendGraph J g) = velocity J g from funext fun x ↦ (h.extended_deriv x).deriv,
    hv.deriv]
  have hp := h.curvature _ (J.clip_range t)
  have ha : 0 ≤ J.cut t := J.cut.nonneg
  have hb : J.cut t ≤ 1 := J.cut.le_one
  rcases ha.eq_or_lt with e|e
  · rw [← e]; norm_num
  · exact add_pos_of_pos_of_nonneg (mul_pos hp e) (by linarith)

theorem velocity_bound {x : ℝ} (hx : |x| ≤ 11/10) : |velocity J g x| ≤ 3/4 := by
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 32)]
  linarith [h.slope _ (J.clip_range x),(J.abs_clip x).2]

end Arc
end Billiards.Rounding
