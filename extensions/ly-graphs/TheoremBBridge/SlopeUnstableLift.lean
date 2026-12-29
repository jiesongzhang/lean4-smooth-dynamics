import TheoremBBridge.SlopeUnstableField
import TheoremBBridge.SlopeWindowCreate
import TheoremBBridge.VerticalWindow
import TheoremBBridge.LiftedStrongArc

/-! The lift in eigenbasis coordinates, including equivariance of
increments under changes of the chosen initial preimage. -/

open MeasureTheory Manifold Bundle Filter Set
open scoped Topology Manifold ContDiff
open RenormalisationCLT.Pesin

namespace LedrappierYoung.Vertical

noncomputable section
local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.StrongArc.Cone.Backward

variable {M W : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : SmoothFrame 3 M W} {z : W →L[ℝ] ℝ}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

set_option maxHeartbeats 1200000

namespace FlatQuotient

variable (b : Coeff ≃L[ℝ] W) {α : ℝ}

theorem deriv_lift {f : C1PlusHolderDiffeo I(3) M α} (U : FlatLift Q f z)
    (x : Coeff) :
    fderiv ℝ (fun y => b.symm (U.F (b y))) x = Q.inBasis b f (U.proj (b x)) := by
  have h := U.smooth.differentiable one_ne_zero
  have hd := b.symm.hasFDerivAt.comp x ((h (b x)).hasFDerivAt.comp x b.hasFDerivAt)
  apply ContinuousLinearMap.ext
  intro v
  rw [show fderiv ℝ (fun y => b.symm (U.F (b y))) x = _ from hd.fderiv]
  change b.symm (fderiv ℝ U.F (b x) (b v)) = _
  rw [U.derivative]
  rfl

variable [AddCommGroup M] (B : FlatQuotient Q)

theorem deck {g : C1PlusHolderDiffeo I(3) M α} {G : Coeff → Coeff}
    (hg : ContDiff ℝ 1 G)
    (hd : ∀ x, fderiv ℝ G x = Q.inBasis b g (B.proj (b x)))
    (x y : Coeff) (he : B.proj (b x) = B.proj (b y)) (v : Coeff) :
    G (x+v) - G x = G (y+v) - G y := by
  have h (x w : Coeff) : HasFDerivAt (fun u => G (x+u) - G x)
      (Q.inBasis b g (B.proj (b (x+w)))) w := by
    have hh := (hg.differentiable one_ne_zero (x+w)).hasFDerivAt
    rw [hd] at hh
    have hi := (hasFDerivAt_id (𝕜 := ℝ) w).const_add x
    exact (hh.comp w hi).sub_const _
  have ht : (fun u => G (x+u) - G x) = (fun u => G (y+u) - G y) := by
    refine eq_of_fderiv_eq (fun u => (h x u).differentiableAt)
      (fun u => (h y u).differentiableAt) (fun u => ?_) 0 (by simp)
    rw [(h x u).fderiv,(h y u).fderiv]
    simp only [map_add,he]
  exact congrFun ht v

theorem exists_homeo (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (U : FlatLift Q f z) (S : FlatLift Q f.symm z)
    (hU : U.proj = B.proj) (hS : S.proj = B.proj)
    (hl : Function.LeftInverse S.F U.F) (hr : Function.RightInverse S.F U.F) :
    ∃ F : Coeff ≃ₜ Coeff, ContDiff ℝ 1 F ∧ ContDiff ℝ 1 F.symm ∧
      (∀ x, b (F.symm x) = S.F (b x)) ∧
      (∀ x, B.proj (b (F x)) = f (B.proj (b x))) ∧
      (∀ x, B.proj (b (F.symm x)) = f.symm (B.proj (b x))) ∧
      (∀ x, fderiv ℝ F x = Q.inBasis b (C1PlusHolderDiffeo.ofContMDiffTwo f) (B.proj (b x))) ∧
      (∀ x, fderiv ℝ F.symm x = Q.inBasis b (C1PlusHolderDiffeo.ofContMDiffTwo f.symm)
        (B.proj (b x))) := by
  let e : W ≃ₜ W := ⟨⟨U.F,S.F,hl,hr⟩,U.smooth.continuous,S.smooth.continuous⟩
  let F := (b.toHomeomorph.trans e).trans b.symm.toHomeomorph
  have hu (x) : b (F x) = U.F (b x) := b.apply_symm_apply _
  have hs (x) : b (F.symm x) = S.F (b x) := b.apply_symm_apply _
  refine ⟨F,b.symm.contDiff.comp (U.smooth.comp b.contDiff),
    b.symm.contDiff.comp (S.smooth.comp b.contDiff),hs,?_,?_,?_,?_⟩
  · intro x
    rw [hu,← hU]
    exact U.cover _
  · intro x
    rw [hs,← hS]
    exact S.cover _
  · intro x
    rw [← hU]
    exact deriv_lift b (f := C1PlusHolderDiffeo.ofContMDiffTwo f) U x
  intro x
  rw [← hS]
  exact deriv_lift b (f := C1PlusHolderDiffeo.ofContMDiffTwo f.symm) S x

end FlatQuotient
end
end LedrappierYoung.Vertical
