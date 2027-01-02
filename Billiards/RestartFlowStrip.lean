module

public import Billiards.RestartFlowChords

/-!
# The oblique legs miss the testing strip

All legs except the last lie to the left of the strip. At the last
oblique leg both endpoints satisfy a common affine inequality involving
the sign of the height of the last cap. This puts the whole low part
of that segment strictly to the right of the strip.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {f : Frame E} {P : ℕ → E} {n : ℕ} {y z : ℝ}

theorem cap_bounds {p : E} (h : ‖p - f.V‖ ≤ 1/64 ∨ ‖p + f.V‖ ≤ 1/64) :
    -1/64 ≤ X f p ∧ X f p ≤ 1/64 ∧ (63/64 ≤ Y f p ∨ Y f p ≤ -63/64) := by
  have ortho : ⟪f.V,f.H⟫_ℝ = 0 := (real_inner_comm _ _).trans f.orth
  unfold X Y
  rcases h with h | h
  · have a := abs_le.mp (abs_real_inner_le_norm (p-f.V) f.H)
    have b := abs_le.mp (abs_real_inner_le_norm (p-f.V) f.V)
    rw [inner_sub_left, ortho, f.h_unit] at a
    rw [inner_sub_left, real_inner_self_eq_norm_sq, f.v_unit] at b
    exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · have a := abs_le.mp (abs_real_inner_le_norm (p+f.V) f.H)
    have b := abs_le.mp (abs_real_inner_le_norm (p+f.V) f.V)
    rw [inner_add_left, ortho, f.h_unit] at a
    rw [inner_add_left, real_inner_self_eq_norm_sq, f.v_unit] at b
    exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩

theorem affine_bound {a b r t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : r ≤ a) (hb : r ≤ b) : r ≤ (1-t)*a+t*b := by
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hb ht]

namespace Polygon

variable (h : Polygon O f n y z P)
include h

theorem before_right (i : ℕ) (hi : i < n) : X f (P i) ≤ 1/64 := by
  by_cases e : i = 0
  · obtain ⟨a, ha, he⟩ := h.left
    rw [e, he, X_coord]
    linarith
  · exact (cap_bounds (h.cap i (by omega) hi)).2.1

theorem position (i : ℕ) (hi : i < n) (s : ℝ) :
    (advance (vertex f P n i) s).1 =
      (1-s/leg P i) • P i + (s/leg P i) • P (i+1) := by
  have hvel : P (i+1) = P i + leg P i • outgoing f P n i := (arrival (P := P) (f := f) i hi).symm
  have hp : 0 < leg P i := by linarith [h.leg_bound i hi]
  change P i + s • outgoing f P n i = _
  calc
    _ = (1-s/leg P i) • P i + (s/leg P i) • (P i + leg P i • outgoing f P n i) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hp.ne', sub_smul, one_smul]
      abel
    _ = _ := by rw [← hvel]

theorem avoids {δ : ℝ} (hd : δ ≤ 1/64) (hz : z ∈ Set.Ioo (-δ) δ)
    (i : ℕ) (hi : i < n) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ leg P i)
    (hx : X f (advance (vertex f P n i) s).1 ∈ Set.Ioo (7/16) (9/16))
    (hy : Y f (advance (vertex f P n i) s).1 ∈ Set.Ioo (-δ) δ) : False := by
  let t := s / leg P i
  have hp : 0 < leg P i := by linarith [h.leg_bound i hi]
  have ht₀ : 0 ≤ t := div_nonneg hs hp.le
  have ht₁ : t ≤ 1 := (div_le_one hp).mpr ht
  have ex : X f (advance (vertex f P n i) s).1 =
      (1-t)*X f (P i) + t*X f (P (i+1)) := by
    rw [h.position i hi]
    simp only [X, inner_add_left, real_inner_smul_left, t]
  have ey : Y f (advance (vertex f P n i) s).1 =
      (1-t)*Y f (P i) + t*Y f (P (i+1)) := by
    rw [h.position i hi]
    simp only [Y, inner_add_left, real_inner_smul_left, t]
  rcases lt_or_eq_of_le (show i+1 ≤ n from hi) with lt | eq
  · have a := h.before_right i hi
    have b := h.before_right (i+1) lt
    linarith [hx.1, mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht₁),
      mul_le_mul_of_nonneg_left b ht₀]
  · obtain ⟨b, hb, eb⟩ := h.right
    have hip : 0 < i := by have := h.count; omega
    obtain ⟨lo, _, plus | minus⟩ := cap_bounds (h.cap i hip hi)
    · have a : 47/64 ≤ X f (P i) + Y f (P i) := by linarith
      have b' : 47/64 ≤ X f (P (i+1)) + Y f (P (i+1)) := by
        rw [eq, eb, X_coord, Y_coord]
        linarith [hz.1]
      linarith [affine_bound ht₀ ht₁ a b', hx.2, hy.2]
    · have a : 47/64 ≤ X f (P i) - Y f (P i) := by linarith
      have b' : 47/64 ≤ X f (P (i+1)) - Y f (P (i+1)) := by
        rw [eq, eb, X_coord, Y_coord]
        linarith [hz.2]
      linarith [affine_bound ht₀ ht₁ a b', hx.2, hy.1]

end Polygon
end Billiards.Flow
