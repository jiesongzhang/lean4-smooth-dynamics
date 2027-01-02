module

public import Billiards.Angle
public import Billiards.Walls
public import Billiards.EffectiveRadial
public import Billiards.Products
public import Billiards.PeriodicWeights

@[expose] public section

/-!
# A numerical criterion for a computable periodic parametrization

A single value sampler for the polar defining function suffices when
the two coordinate functions have Gevrey bounds. The radius itself is
found by a search through strict inequalities. It need not be supplied
by a program.
-/

noncomputable section
namespace Billiards.Polar
open Optics Rounding Effective
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {f : Frame E} {r : ℝ → ℝ}

def NamedCurve (f : Frame E) (γ : ℝ → E) : Prop :=
  SmoothName (X f ∘ γ) ∧ SmoothName (Y f ∘ γ)

theorem samples_xy (h : Positive F) (h₀ : F 0 < 1)
    (hc : IsCompact (domain F)) (hs : PolarSamples f F)
    (hp : ∀ t, 0 < r t) (he : ∀ t, F (curve f r t) = 1) :
    Sampled (X f ∘ curve f r) ∧ Sampled (Y f ∘ curve f r) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  have hr : Names (fun d : Number ↦ r (real d)) := radius_sampled h h₀ hs hp he
  have hb (d : Number) : ‖r (real d)‖ ≤ max B 1 := by
    have ht : ‖curve f r (real d)‖ ≤ B := hB _ (he _).le
    rw [curve,norm_smul,unit_direction,mul_one] at ht
    exact ht.trans (le_max_left _ _)
  have h₁ : Names (fun d : Number ↦ Real.cos (real d)) := samples_cos
  have h₂ : Names (fun d : Number ↦ Real.sin (real d)) := samples_sin
  have hx : X f ∘ curve f r = fun t ↦ r t * Real.cos t := by
    funext t
    rw [Function.comp_apply,curve,X,real_inner_smul_left,direction,f.coord_h]
  have hy : Y f ∘ curve f r = fun t ↦ r t * Real.sin t := by
    funext t
    rw [Function.comp_apply,curve,Y,real_inner_smul_left,direction,f.coord_v]
  rw [hx,hy]
  exact ⟨hr.product h₁ hb (fun _ ↦ by
      rw [Real.norm_eq_abs]; exact (Real.abs_cos_le_one _).trans (le_max_right _ _)),
    hr.product h₂ hb (fun _ ↦ by
      rw [Real.norm_eq_abs]; exact (Real.abs_sin_le_one _).trans (le_max_right _ _))⟩

theorem named_curve (h : Positive F) (h₀ : F 0 < 1)
    (hc : IsCompact (domain F)) (hs : PolarSamples f F)
    (hp : ∀ t, 0 < r t) (he : ∀ t, F (curve f r t) = 1)
    (ht : Function.Periodic (curve f r) (2*Real.pi))
    (hx : Gevrey.Global (X f ∘ curve f r)) (hy : Gevrey.Global (Y f ∘ curve f r)) :
    NamedCurve f (curve f r) := by
  obtain ⟨sx,sy⟩ := samples_xy h h₀ hc hs hp he
  have hn : 0 < 2*Real.pi := by positivity
  exact ⟨Gevrey.periodic_evaluation hn (fun t ↦ congrArg (X f) (ht t)) hx sx,
    Gevrey.periodic_evaluation hn (fun t ↦ congrArg (Y f) (ht t)) hy sy⟩

end Billiards.Polar
