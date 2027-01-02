module

public import Billiards.Radial

/-!
# The two strict tests along a radial line
-/

@[expose] public section
noncomputable section
namespace Billiards.Polar
open Rounding Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : E → ℝ} {p : E} {a b : ℝ}

theorem radial_inner (h : Positive F) (h₀ : F 0 < 1) (ha : 0 < a) (he : F (a • p) = 1)
    (hb : 0 ≤ b) (hl : b < a) : F (b • p) < 1 := by
  by_contra! hh
  have hx : Continuous (fun x : ℝ ↦ F (x • p)) :=
    h.smooth.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨c,hc,hc'⟩ := intermediate_value_Icc hb hx.continuousOn
    (show (1:ℝ) ∈ Icc (F ((0:ℝ) • p)) (F (b • p)) from ⟨by simpa using h₀.le,hh⟩)
  have hp : 0 < c := by
    refine lt_of_le_of_ne hc.1 ?_
    intro e
    subst c
    exact h₀.ne (by simpa using hc')
  exact (hc.2.trans_lt hl).ne (radial_unique h h₀ ha he hp hc')

theorem radial_outer (h : Positive F) (h₀ : F 0 < 1) (ha : 0 < a) (he : F (a • p) = 1)
    (hl : a < b) : 1 < F (b • p) := by
  have hp : p ≠ 0 := by
    rintro rfl
    rw [smul_zero] at he
    exact h₀.ne he
  have hne : b • p ≠ a • p := by
    intro e
    have hh : (b-a) • p = 0 := by rw [sub_smul,e,sub_self]
    exact hp ((smul_eq_zero.mp hh).resolve_left (sub_pos.mpr hl).ne')
  have hh := h.strict_support hne
  rw [← sub_smul,map_smul,smul_eq_mul,he] at hh
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hl) (radial_positive h h₀ ha he)).trans hh)

theorem radial_tests (h : Positive F) (h₀ : F 0 < 1) (ha : 0 < a) (he : F (a • p) = 1)
    (hb : 0 ≤ b) :
    (F (b • p) < 1 ↔ b < a) ∧ (1 < F (b • p) ↔ a < b) := by
  rcases lt_trichotomy b a with hl|rfl|hl
  · have hh := radial_inner h h₀ ha he hb hl
    exact ⟨iff_of_true hh hl,iff_of_false hh.not_gt hl.not_gt⟩
  · simp [he]
  · have hh := radial_outer h h₀ ha he hl
    exact ⟨iff_of_false hh.not_gt hl.not_gt,iff_of_true hh hl⟩

end Billiards.Polar
