module

public import Billiards.EntropyPlane
public import Billiards.Radial

/-! # Smooth simple closed parametrization of the boundary -/

@[expose] public section
noncomputable section
namespace Billiards.Polar
open Real Set Rounding Entropy Optics
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {f : Frame E} {O : Oval E}

structure Parametrizes (O : Oval E) (γ : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ γ
  periodic : Function.Periodic γ (2*π)
  immersion : ∀ t, deriv γ t ≠ 0
  simple : ∀ s t, s < t → t < s + 2*π → γ s ≠ γ t
  image : range γ = frontier O.body

theorem parametrization (full : Full f) (h : RegularOval O) :
    ∃ γ : ℝ → E, Parametrizes O γ := by
  obtain ⟨F,hf,h₀,hb,he,_,_⟩ := h
  have hc : IsCompact (domain F) := hb ▸ O.compact
  obtain ⟨r,hp,hr,hper,hray⟩ := radius f hf h₀ hc
  refine ⟨curve f r,hr.smul (smooth_direction f),?_,regular f r hp hr,
    fun _ _ ↦ simple f r hp,?_⟩
  · intro t
    rw [curve,curve,hper t,periodic_direction f t]
  · ext p
    rw [he]
    constructor
    · rintro ⟨t,rfl⟩
      exact hray t
    · intro h₁
      have hn : p ≠ 0 := by
        intro hh
        rw [hh] at h₁
        exact h₀.ne h₁
      have hu := norm_pos_iff.mpr hn
      obtain ⟨t,ht⟩ := onto full (norm_dir hu)
      have hh : ‖p‖ • direction f t = p := by rw [ht,rescale_dir]
      have hs := radial_unique hf h₀ (hp t) (show F (r t • direction f t) = 1 from hray t)
        hu (by rw [hh,h₁])
      exact ⟨t,by rw [curve,← hs,hh]⟩

end Billiards.Polar
