module

public import Billiards.EntropyOptics
public import Billiards.Parameters

/-!
# Smooth sides and uniform estimates over all branches

A single C¹ graph containing every left endpoint has bounded derivative
on the closed vertical strip. The analogous assertion for the right side
is applied to the next, not the current, configuration.
-/

@[expose] public section

namespace Billiards.Entropy

open Billiards.Coding Billiards.Restart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℝ}

theorem smooth_lipschitz {γ : ℝ → E}
    (hδ : 0 < δ) (h : ContDiffOn ℝ 1 γ (Set.Icc (-δ) δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Ioo (-δ) δ, ∀ y ∈ Set.Ioo (-δ) δ,
      ‖γ x - γ y‖ ≤ C * |x - y| := by
  have hd := h.continuousOn_fderivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl
  obtain ⟨C, bound⟩ := isCompact_Icc.bddAbove_image hd.norm
  refine ⟨max 1 C, lt_max_of_lt_left one_pos, ?_⟩
  intro x hx y hy
  rw [← Real.norm_eq_abs]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_fderivWithin_le
    (h.differentiableOn one_ne_zero)
    (fun z hz => le_trans (bound ⟨z, hz, rfl⟩) (le_max_right _ _))
    (Set.Ioo_subset_Icc_self hy) (Set.Ioo_subset_Icc_self hx)

variable {Q A : Type} {T : Table Q A} {blank : A}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : V × V → V × V} {D : ReturnData T F}

theorem CapRealization.of_smooth_sides (G : CapRealization D)
    (P : Parameters A Q blank δ) (hδ : 0 < δ)
    {L R : ℝ → V} (hL : ContDiffOn ℝ 1 L (Set.Icc (-δ) δ))
    (hR : ContDiffOn ℝ 1 R (Set.Icc (-δ) δ))
    (left : ∀ c, (G.left c).pt = L (height P.alphabet P.label P.scale c))
    (right : ∀ c, (G.right c).pt = R (height P.alphabet P.label P.scale (T.step c))) :
    G.SideBound (height P.alphabet P.label P.scale) := by
  obtain ⟨a, ha, hl⟩ := smooth_lipschitz hδ hL
  obtain ⟨b, _, hr⟩ := smooth_lipschitz hδ hR
  refine ⟨max a b, lt_max_of_lt_left ha, ?_⟩
  intro c d
  rw [left, left, right, right]
  exact ⟨(hl _ (P.fits_height c) _ (P.fits_height d)).trans
           (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
         (hr _ (P.fits_height (T.step c)) _ (P.fits_height (T.step d))).trans
           (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩

end Billiards.Entropy
