module

public import Billiards.OpticsGevreyFormula
public import Billiards.OpticsGevreyLinked
public import Billiards.Parametrization

@[expose] public section

/-!
# Simultaneous Gevrey regularity of the closed oval

The radius of the rounded implicit level set solves a scalar differential
equation whose denominator is strictly positive by radial transversality.
All constants are uniform over each compact angle interval.
-/

noncomputable section
open Set
open scoped ContDiff InnerProductSpace

namespace Billiards.Optics.Gevrey

open Entropy Polar Rounding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Frame E} {r : ℝ → ℝ} {S : Set ℝ}

/-- The coordinate description is with respect to the fixed orthonormal
frame. Both coordinate functions have Gevrey bounds on every compact set. -/
def Regular (f : Frame E) (O : Oval E) : Prop :=
  ∃ γ : ℝ → E, Parametrizes O γ ∧ Global (X f ∘ γ) ∧ Global (Y f ∘ γ)

namespace Seal

theorem trackMax {F G : ℝ → ℝ → ℝ} (hs : IsCompact S)
    (h : Track S r F) (k : Track S r G) :
    Track S r (fun t x => smoothMax gap (F t x) (G t x)) :=
  k.add ((h.sub k).comp hs (soft_global gap_pos))

theorem x_eq (f : Frame E) (x t : ℝ) :
    X f (x • direction f t) = x * Real.cos t := by
  rw [X,real_inner_smul_left,direction,f.coord_h]

theorem y_eq (f : Frame E) (x t : ℝ) :
    Y f (x • direction f t) = x * Real.sin t := by
  rw [Y,real_inner_smul_left,direction,f.coord_v]

variable {L R C : Wall}

set_option maxHeartbeats 600000 in
theorem trackField (f : Frame E) (hs : IsCompact S) (hr : ContDiff ℝ ∞ r)
    (hL : Global L.g) (hR : Global R.g) (hC : Global C.g) :
    Track S r (fun t x => field f L R C (x • direction f t)) := by
  have hx : Track S r (fun t x => X f (x • direction f t)) := by
    simp_rw [x_eq]
    exact (Track.snd S hr).mul ((Track.fst r hs).comp hs cos_global) hs
  have hy : Track S r (fun t x => Y f (x • direction f t)) := by
    simp_rw [y_eq]
    exact (Track.snd S hr).mul ((Track.fst r hs).comp hs sin_global) hs
  have h₁ := ((hy.comp hs hL).sub hx).comp hs exp_global
  have h₂ := ((hy.comp hs hR).add hx).comp hs exp_global
  have h₃ := ((hx.comp hs hC).sub hy).comp hs exp_global
  have h₄ := ((hx.comp hs hC).add hy).comp hs exp_global
  exact trackMax hs (trackMax hs h₁ h₂) (trackMax hs h₃ h₄)

theorem radius_global (hf : Positive (field f L R C)) (h₀ : field f L R C 0 < 1)
    (hL : Global L.g) (hR : Global R.g) (hC : Global C.g)
    (hp : ∀ t, 0 < r t) (hr : ContDiff ℝ ∞ r) (he : ∀ t, field f L R C (curve f r t) = 1) :
    Global r := by
  intro S hs
  refine (trackField f hs hr hL hR hC).implicit hs hr he ?_
  intro t
  have hd : HasDerivAt (fun x : ℝ => x • direction f t) (direction f t) (r t) := by
    simpa using (hasDerivAt_id' (r t)).smul_const (direction f t)
  have ht := ((hf.smooth.differentiable (by simp) (r t • direction f t)).hasFDerivAt.comp_hasDerivAt
    (r t) hd).deriv
  have hu := radial_positive hf h₀ (hp t) (p := direction f t) (he t)
  exact lt_of_lt_of_eq hu ht.symm

theorem closed [ProperSpace E] (full : Full f) (hf : Positive (field f L R C))
    (h₀ : field f L R C 0 < 1) (hc : IsCompact (domain (field f L R C)))
    (hL : Global L.g) (hR : Global R.g) (hC : Global C.g) :
    Regular f (hf.oval hc h₀) := by
  obtain ⟨r,hp,hr,hper,hray⟩ := radius f hf h₀ hc
  have hrad := radius_global hf h₀ hL hR hC hp hr hray
  refine ⟨curve f r,⟨hr.smul (smooth_direction f),?_,regular f r hp hr,
    fun _ _ => simple f r hp,?_⟩,?_,?_⟩
  · intro t
    rw [curve,curve,hper t,periodic_direction f t]
  · ext p
    change p ∈ range (curve f r) ↔ p ∈ frontier (domain (field f L R C))
    constructor
    · rintro ⟨t,rfl⟩
      exact hf.frontier_mem h₀ (hray t)
    · intro hx
      have h₁ := hf.boundary hx
      have hn : p ≠ 0 := by
        intro hh
        rw [hh] at h₁
        exact h₀.ne h₁
      have hu := norm_pos_iff.mpr hn
      obtain ⟨t,ht⟩ := onto full (norm_dir hu)
      have hh : ‖p‖ • direction f t = p := by rw [ht,rescale_dir]
      have hq := radial_unique hf h₀ (hp t)
        (show field f L R C (r t • direction f t) = 1 from hray t) hu (by rw [hh,h₁])
      exact ⟨t,by rw [curve,← hq,hh]⟩
  · have hh : X f ∘ curve f r = fun t => r t * Real.cos t := funext fun t => x_eq f _ _
    rw [hh]
    exact fun S hs => (hrad S hs).mul (cos_global S hs)
  · have hh : Y f ∘ curve f r = fun t => r t * Real.sin t := funext fun t => y_eq f _ _
    rw [hh]
    exact fun S hs => (hrad S hs).mul (sin_global S hs)

end Seal
end Billiards.Optics.Gevrey
