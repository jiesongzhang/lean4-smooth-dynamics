/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PlaqueContraction
public import SmoothDynamics.RankOne.TransverseFrame

/-!
# Invariance from one-step plaque germs

A smooth map that takes each plaque germ into the corresponding germ at
its image preserves the tangent subspaces. For a diffeomorphism this
gives equivariance of the canonical projections for every positive and
negative iterate. The hypotheses involve only the forward map.
-/

@[expose] public section

open Bundle Function Filter Set Topology Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}

/-- It suffices to check intertwining for one step. -/
theorem intertwines_of_step [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → M} (hf : ContMDiff I I ∞ f)
    (h : ∀ x v, mfderiv I I f x (P x v) = P (f x) (mfderiv I I f x v)) :
    IntertwinesIterates f (tangentIterates I f) P := by
  intro n x v
  unfold tangentIterates
  induction n with
  | zero =>
    rw [iterate_zero, mfderiv_id]
    rfl
  | succ n ih =>
    rw [iterate_succ', mfderiv_comp x (hf.mdifferentiable (by simp) _)
      ((hf.iterate n).mdifferentiable (by simp) x)]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih, h]
    rfl

/-- No extra hypothesis on the inverse plaque germs is needed. -/
theorem inverse_step {g : M ≃ₘ⟮I, I⟯ M}
    (h : ∀ x v, mfderiv I I g x (P x v) = P (g x) (mfderiv I I g x v))
    (x : M) (v : TangentSpace I x) :
    mfderiv I I g.symm x (P x v) = P (g.symm x) (mfderiv I I g.symm x v) := by
  have hi : Injective (mfderiv I I g (g.symm x)) := by
    rw [← g.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (g.mfderivToContinuousLinearEquiv (by simp) (g.symm x)).injective
  apply hi
  rw [h]
  have hd := mfderiv_comp x (g.contMDiff.mdifferentiable (by simp) (g.symm x))
    (g.symm.contMDiff.mdifferentiable (by simp) x)
  have hh (w : TangentSpace I x) := DFunLike.congr_fun hd w
  simp only [ContinuousLinearMap.comp_apply] at hh
  rw [← hh, ← hh]
  change mfderiv I I (g ∘ g.symm) x (P x v) =
    P ((g ∘ g.symm) x) (mfderiv I I (g ∘ g.symm) x v)
  rw [show g ∘ g.symm = id from funext g.apply_symm_apply, mfderiv_id]
  rfl


variable {J W : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : M → M} {p : M → J → M} {e : M → W}

/-- A differentiable pointwise coordinate change at the center, defined only
as a germ. No uniform estimates on these changes are needed. -/
def PreservesPlaques (g : M → M) (p : M → J → M) : Prop :=
  ∀ x, ∃ r : J → J, r 0 = 0 ∧ DifferentiableAt ℝ r 0 ∧
    g ∘ p x =ᶠ[𝓝 0] p (g x) ∘ r

/-- A one-step map of plaque germs gives the required inclusion of
their tangent spaces by differentiation in an ambient immersion. -/
theorem RegularPlaques.invariant (hp : RegularPlaques I p W)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hi : ∀ y, Injective (mfderiv I 𝓘(ℝ, W) e y))
    (hg : ContMDiff I I ∞ g) (h : PreservesPlaques g p) (x : M) (v : J) :
    ∃ w : J, mfderiv I I g x (centerTangent I (p x) (hp.center x) v) =
      centerTangent I (p (g x)) (hp.center (g x)) w := by
  obtain ⟨r, hr, hdr, hcomp⟩ := h x
  refine ⟨fderiv ℝ r 0 v, hi _ ?_⟩
  have heq : observedPlaques g e p (1, x) =ᶠ[𝓝 0] (e ∘ p (g x)) ∘ r :=
    hcomp.fun_comp e
  have htest : ContDiffAt ℝ ∞ (e ∘ p (g x)) 0 :=
    contMDiffAt_iff_contDiffAt.mp ((he _).comp _ (hp.smooth _ _ (Metric.mem_ball_self one_pos)))
  have hd : DifferentiableAt ℝ (e ∘ p (g x)) (r 0) := by
    rw [hr]
    exact htest.differentiableAt (by simp)
  have hh := hp.chain he hg 1 x v
  rw [heq.fderiv_eq, fderiv_comp 0 hd hdr, hr, ContinuousLinearMap.comp_apply] at hh
  rw [centerTangent_test (hp.center (g x)) (hp.smooth _ _ (Metric.mem_ball_self one_pos)) he]
  exact hh


/-- Setwise preservation of plaque germs suffices if the target
coordinates have a differentiable left inverse. -/
theorem RegularPlaques.preserves_of_mapsTo (hp : RegularPlaques I p W)
    (hg : ContMDiff I I ∞ g)
    (hl : ∀ y, ∃ b : M → J, MDifferentiableAt I 𝓘(ℝ, J) b y ∧
      ∀ u ∈ Metric.ball (0 : J) 1, b (p y u) = u)
    (hm : ∀ x, ∀ᶠ u in 𝓝 (0 : J), g (p x u) ∈ p (g x) '' Metric.ball (0 : J) 1) :
    PreservesPlaques g p := by
  intro x
  obtain ⟨b, hb, hi⟩ := hl (g x)
  have h0 := hi 0 (Metric.mem_ball_self one_pos)
  rw [hp.center] at h0
  refine ⟨b ∘ g ∘ p x, by simpa only [comp_apply, hp.center] using h0, ?_, ?_⟩
  · apply mdifferentiableAt_iff_differentiableAt.mp
    have h' : MDifferentiableAt I 𝓘(ℝ, J) b ((g ∘ p x) 0) := by
      simpa only [comp_apply, hp.center] using hb
    exact h'.comp _ ((hg.mdifferentiable (by simp) _).comp _
      ((hp.smooth _ _ (Metric.mem_ball_self one_pos)).mdifferentiableAt (by simp)))
  · filter_upwards [hm x] with u hu
    obtain ⟨v, hv, h⟩ := hu
    simp only [comp_apply, ← h, hi v hv]

end SmoothDynamics.RankOne
