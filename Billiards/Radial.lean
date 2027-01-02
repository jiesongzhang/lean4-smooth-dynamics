module

public import Billiards.Level
public import Billiards.Directions
public import Billiards.Implicit

/-!
# Periodic parametrization of the smooth level set

The strict support inequality implies radial transversality and uniqueness
on each positive ray. Compactness supplies existence. The scalar implicit
function lemma gives a global smooth positive radius.
-/

@[expose] public section
noncomputable section
namespace Billiards.Polar
open Rounding Entropy Optics Set Real
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : E → ℝ} {p : E} {a b : ℝ}

theorem radial_positive (h : Positive F) (h₀ : F 0 < 1) (ha : 0 < a) (he : F (a • p) = 1) :
    0 < fderiv ℝ F (a • p) p := by
  have hn : 0 ≠ a • p := fun e ↦ h₀.ne (by rwa [e])
  have hh := h.strict_support hn
  rw [zero_sub,map_neg,map_smul,smul_eq_mul,he] at hh
  by_contra! hk
  linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hk]

theorem smaller (h : Positive F) (h₀ : F 0 < 1) (ha : 0 < a) (he : F (a • p) = 1)
    (hb : F (b • p) = 1) : b ≤ a := by
  have hp : p ≠ 0 := by
    rintro rfl
    rw [smul_zero] at he
    exact h₀.ne he
  by_contra! hlt
  have hne : b • p ≠ a • p := by
    intro h'
    have hh : (b-a) • p = 0 := by rw [sub_smul,h',sub_self]
    exact hp ((smul_eq_zero.mp hh).resolve_left (sub_pos.mpr hlt).ne')
  have HH := h.strict_support hne
  rw [← sub_smul,map_smul,smul_eq_mul,hb,he,sub_self] at HH
  exact (mul_pos (sub_pos.mpr hlt) (radial_positive h h₀ ha he)).not_ge HH.le

theorem radial_unique (h : Positive F) (h₀ : F 0 < 1) (ha : 0 < a) (he : F (a • p) = 1)
    (hb : 0 < b) (he' : F (b • p) = 1) : b = a :=
  le_antisymm (smaller h h₀ ha he he') (smaller h h₀ hb he' he)

theorem radial_exists (h : Positive F) (h₀ : F 0 < 1)
    (hc : IsCompact (domain F)) (hp : ‖p‖ = 1) :
    ∃ a : ℝ, 0 < a ∧ F (a • p) = 1 := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let R := |B|+1
  have hr : 0 < R := by unfold R; positivity
  have hout : 1 < F (R • p) := by
    by_contra! he
    have hb : ‖R • p‖ ≤ B := hB _ he
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hp,mul_one] at hb
    unfold R at hb
    linarith [le_abs_self B]
  have hx : Continuous (fun x : ℝ ↦ F (x • p)) :=
    h.smooth.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hr.le hx.continuousOn
    (show (1:ℝ) ∈ Icc (F ((0:ℝ) • p)) (F (R • p)) from ⟨by simpa using h₀.le,hout.le⟩)
  refine ⟨a,lt_of_le_of_ne ha.1 ?_,he⟩
  intro e
  subst a
  exact h₀.ne (by simpa using he)

def eqn (f : Frame E) (F : E → ℝ) (z : ℝ × ℝ) := F (z.2 • direction f z.1)

theorem radius (f : Frame E) (h : Positive F) (h₀ : F 0 < 1)
    (hc : IsCompact (domain F)) :
    ∃ r : ℝ → ℝ, (∀ t, 0 < r t) ∧ ContDiff ℝ ∞ r ∧ Function.Periodic r (2*π) ∧
      ∀ t, F (curve f r t) = 1 := by
  choose r hp he using fun t ↦ radial_exists h h₀ hc (unit_direction f t)
  have hs : ContDiff ℝ ∞ (eqn f F) :=
    h.smooth.comp (contDiff_snd.smul ((smooth_direction f).comp contDiff_fst))
  refine ⟨r,hp,smooth_root hs r hp he ?_ ?_,?_,he⟩
  · intro t b hb he'
    exact radial_unique h h₀ (hp t) (he t) hb he'
  · intro t
    have hd : HasDerivAt (fun x : ℝ ↦ x • direction f t) (direction f t) (r t) := by
      simpa using (hasDerivAt_id' (r t)).smul_const (direction f t)
    have ht := ((h.smooth.differentiable (by simp) (r t • direction f t)).hasFDerivAt.comp_hasDerivAt (r t) hd).deriv
    intro hn
    exact (radial_positive h h₀ (hp t) (he t)).ne' (ht.symm.trans hn)
  · intro t
    have hh := he (t + 2*π)
    rw [periodic_direction f t] at hh
    exact radial_unique h h₀ (hp t) (he t) (hp _) hh

end Billiards.Polar
