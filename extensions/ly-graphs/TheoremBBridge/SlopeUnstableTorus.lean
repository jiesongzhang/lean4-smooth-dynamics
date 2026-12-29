import TheoremBBridge.SlopeUnstableTangentLine
import TheoremBBridge.SlopeUnstableArc

/-!
# Strong arcs for a small perturbation on a flat quotient

The assumptions concern only derivative and tangent-line closeness
and the covering pair. The strong arcs are obtained by bounded backward
orbits in the eigenbasis, then reparametrized by arclength in the original
isometric frame. They are defined for all real parameters on the cover.
-/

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

variable [AddCommGroup M] (B : FlatQuotient Q)

/-- A uniform neighbourhood of the model in the operator and line metrics. -/
theorem strong_graphs (b : Coeff ≃L[ℝ] W)
    (A : W →L[ℝ] W) (r : Fin 3 → ℝ)
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|) :
    ∃ ε > (0 : ℝ), ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
      {L : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)} (hL : InvariantTangentLine 3 f L),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      (∀ x, dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) hL x)
        (antipodes (column b 2)) < ε) →
      ∀ {z : W →L[ℝ] ℝ} (U : FlatLift Q f z) (S : FlatLift Q f.symm z),
      U.proj = B.proj → S.proj = B.proj →
      Function.LeftInverse S.F U.F → Function.RightInverse S.F U.F →
      Nonempty (LiftedStrongArc Q B.proj S.F L) := by
  obtain ⟨ε,hε,h⟩ := tangent_tolerance Q b A r hA hu hs hc hf
  refine ⟨ε,hε,?_⟩
  intro f L hL hD hE z U S hU hS hl hr
  let g := C1PlusHolderDiffeo.ofContMDiffTwo f
  let gi := C1PlusHolderDiffeo.ofContMDiffTwo f.symm
  obtain ⟨he,⟨p,P,hm⟩,δ,γ,H⟩ := h g hL hD hE
  obtain ⟨F,hF,hi,hs',h₁,h₂,hd,hd'⟩ := B.exists_homeo b f U S hU hS hl hr
  obtain ⟨ρ,K,hgap,H'⟩ := B.lift_bounds b hF hd H hs hc
  have ht := B.lifted_field b (f := g) H' hF h₁ hd hgap H P hm
  have hb := B.back_field b f hL he hd' ht
  apply B.of_length b H' hF hi S.F hs' ht hb
  refine graph_fiber H' (fun x => B.proj (b x)) ?_ (B.deck b (g := gi) hi hd')
  intro x y hx
  exact (h₂ x).trans ((congrArg f.symm hx).trans (h₂ y).symm)

end FlatQuotient
end
end LedrappierYoung.Vertical
