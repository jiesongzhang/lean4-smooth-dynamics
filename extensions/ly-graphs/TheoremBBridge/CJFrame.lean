import TheoremBBridge.CJManifold
import TheoremBBridge.SlopeUnstableLift

/-!
# The acceleration field on a compact flat quotient

The frame supplies three smooth columns of the tangent action. The
acceleration field is obtained on the base and works on every lift.
In particular the hypotheses do not include differentiability of the
center line in directions transverse to itself.
-/

open Manifold Bundle Filter Set
open scoped Topology Manifold ContDiff
open RenormalisationCLT.Pesin

namespace LedrappierYoung.Vertical.FlatQuotient

noncomputable section
local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.StrongArc.Cone.CenterJet

variable {M W : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : SmoothFrame 3 M W} [AddCommGroup M]
    (B : FlatQuotient Q) (b : Coeff ≃L[ℝ] W) {p : M → Coeff}

set_option maxHeartbeats 1500000

theorem center_columns (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (hp : Continuous p) :
    Columns (fun x => B.proj (b x)) p
      (Q.inBasis b (C1PlusHolderDiffeo.ofContMDiffTwo f)) := by
  let g := C1PlusHolderDiffeo.ofContMDiffTwo f
  have hf : ContMDiff I(3) I(3) 2 g := f.contMDiff
  have hb : ContMDiff 𝓘(ℝ,Coeff) 𝓘(ℝ,W) 1 b := b.contDiff.contMDiff
  have hh : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,Coeff) 1 b.symm := b.symm.contDiff.contMDiff
  intro i
  have hu : ContMDiff I(3) 𝓘(ℝ,Coeff) 1 (fun x => Q.inBasis b g x (Pi.single i 1)) :=
    hh.comp (Q.smooth_columns g hf (column b i))
  refine ⟨hu.continuous,column_along (pr := ⇑B.proj ∘ ⇑b) (Q.section_cont b p hp) (B.regular.comp hb) ?_ hu⟩
  intro x
  rw [mfderiv_comp x (B.regular.mdifferentiable one_ne_zero _) (hb.mdifferentiable one_ne_zero _),
    ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv,b.hasFDerivAt.fderiv]
  exact B.differential _ _

variable [CompactSpace M]

/-- The same continuous second derivative field works simultaneously at
every point of every lifted center curve with unit center coordinate. -/
theorem center_jets (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    {r : Fin 3 → ℝ} {δ γ : ℝ}
    (P : Cone.Line f.toEquiv (Q.inBasis b (C1PlusHolderDiffeo.ofContMDiffTwo f)) 1 p)
    (hc : r 1 = 1) (hn : Narrow (Q.inBasis b (C1PlusHolderDiffeo.ofContMDiffTwo f)) r δ γ)
    (hδ : 5*δ < γ) (F : Coeff ≃ₜ Coeff) (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm)
    (hpr : ∀ x, B.proj (b (F x)) = f (B.proj (b x)))
    (hd : ∀ x, fderiv ℝ F x = Q.inBasis b (C1PlusHolderDiffeo.ofContMDiffTwo f)
      (B.proj (b x))) :
    ∃ j : M → Coeff, Continuous j ∧ ∀ g : ℝ → Coeff,
      (∀ t, HasDerivAt g (p (B.proj (b (g t)))) t) →
      ContDiff ℝ 2 g ∧ ∀ t,
        HasDerivAt (fun s => p (B.proj (b (g s)))) (j (B.proj (b (g t)))) t := by
  have C : CenterJet.Cover (fun x => B.proj (b x)) F f.toEquiv
      (Q.inBasis b (C1PlusHolderDiffeo.ofContMDiffTwo f)) :=
    ⟨B.regular.continuous.comp b.continuous,f.contMDiff.continuous,
      f.symm.contMDiff.continuous,hF.differentiable one_ne_zero,hi.differentiable one_ne_zero,
      hpr,hd⟩
  exact C.regular P hn hc hδ (B.center_columns b f P.cont)

end
end LedrappierYoung.Vertical.FlatQuotient
