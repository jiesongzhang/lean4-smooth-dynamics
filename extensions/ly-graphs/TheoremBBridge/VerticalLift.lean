import TheoremBBridge.VerticalVolume

/-!
# Constructing the projective action

The projective action is well defined on a bundle of unoriented lines.
Its inverse is the action induced by the inverse derivative. Neither map
has to be specified separately.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open scoped ContDiff
namespace ProjectiveBundle

variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle TX(k,M)]
    [MetricSpace N] [ChartedSpace E(d) N]
    {J : ∀ x : M, TangentSpace I(k) x → N} {proj : N → M}

variable {f : M ≃ M}

/-- Project the image by the actual tangent map of any representative. -/
def forward (P : ProjectiveBundle d k proj J) (f : M ≃ M) (z : N) : N :=
  J (f (proj z)) (mfderiv I(k) I(k) f (proj z) (P.cover z).choose)

private theorem respects (P : ProjectiveBundle d k proj J)
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm)
    {x y : M} {v : TangentSpace I(k) x} {w : TangentSpace I(k) y}
    (hv : v ≠ 0) (hw : w ≠ 0) (he : J x v = J y w) :
    J (f x) (mfderiv I(k) I(k) f x v) = J (f y) (mfderiv I(k) I(k) f y w) := by
  have hxy : x = y := (P.over _ _ hv).symm.trans ((congrArg proj he).trans (P.over _ _ hw))
  subst y
  obtain ⟨r, hr⟩ := (P.same_line hv hw).mp he
  apply (P.same_line ((map_ne_zero_iff _ (tangent_injective hf hi x)).mpr hv)
    ((map_ne_zero_iff _ (tangent_injective hf hi x)).mpr hw)).mpr
  exact ⟨r, by rw [← map_smul, hr]⟩

theorem forward_ray (P : ProjectiveBundle d k proj J)
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm)
    {x : M} {v : TangentSpace I(k) x} (hv : v ≠ 0) :
    P.forward f (J x v) = J (f x) (mfderiv I(k) I(k) f x v) :=
  P.respects hf hi (P.cover _).choose_spec.1 hv (P.cover _).choose_spec.2

theorem forward_inverse (P : ProjectiveBundle d k proj J)
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm) :
    Function.LeftInverse (P.forward f.symm) (P.forward f) := by
  have h (x : M) (v : TangentSpace I(k) x) (hv : v ≠ 0) :
      P.forward f.symm (P.forward f (J x v)) = J x v := by
    rw [P.forward_ray hf hi hv,
      P.forward_ray hi hf ((map_ne_zero_iff _ (tangent_injective hf hi x)).mpr hv),
      ← ContinuousLinearMap.comp_apply,
      ← mfderiv_comp x (hi.mdifferentiable one_ne_zero _) (hf.mdifferentiable one_ne_zero _)]
    change J ((f.symm ∘ f) x) (mfderiv I(k) I(k) (f.symm ∘ f) x v) = J x v
    rw [show f.symm ∘ f = id from funext f.symm_apply_apply, mfderiv_id]
    rfl
  intro z
  obtain ⟨v, hv, he⟩ := P.cover z
  exact (congrArg (P.forward f.symm ∘ P.forward f) he.symm).trans ((h _ _ hv).trans he)

/-- The equivariant bijection on the projective bundle. -/
def lift (P : ProjectiveBundle d k proj J)
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm) : N ≃ N where
  toFun := P.forward f
  invFun := P.forward f.symm
  left_inv := P.forward_inverse hf hi
  right_inv := P.forward_inverse hi hf

theorem lift_action (P : ProjectiveBundle d k proj J)
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm) :
    RayAction k (P.lift hf hi) f J :=
  fun _ _ hv => P.forward_ray hf hi hv

theorem lift_unique (P : ProjectiveBundle d k proj J)
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm)
    {F : N ≃ N} (h : RayAction k F f J) : F = P.lift hf hi := by
  ext z
  obtain ⟨v, hv, he⟩ := P.cover z
  exact (congrArg F he.symm).trans (((h _ _ hv).trans (P.forward_ray hf hi hv).symm).trans
    (congrArg (P.forward f) he))

end ProjectiveBundle
end
end LedrappierYoung.Vertical
