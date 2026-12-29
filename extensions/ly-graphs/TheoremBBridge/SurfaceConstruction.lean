import TheoremBBridge.SurfaceFrame
import TheoremBBridge.CJFrame

/-!
# Local center-unstable surfaces for the perturbation

They exist through every point of the cover, with a common perturbation
window. No invariant volume, Lyapunov exponent or integrability of a
prescribed distribution is used in this construction.
-/

open MeasureTheory Manifold Bundle Filter Set
open scoped Topology Manifold ContDiff
open RenormalisationCLT.Pesin InvariantGraphs

namespace LedrappierYoung.Vertical

noncomputable section
local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.StrongArc.Cone.SheetOrbit

variable {M W : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : SmoothFrame 3 M W}
    {C L : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {r : Fin 3 → ℝ} {δ γ : ℝ} {p : M → Coeff}

namespace FlatQuotient

set_option maxHeartbeats 1400000
open ProjectiveModel

variable [AddCommGroup M] [CompactSpace M] (B : FlatQuotient Q)
    {z : W →L[ℝ] ℝ}

theorem immersed_at (b : Coeff ≃L[ℝ] W)
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (P : Cone.Line f.toEquiv (Q.inBasis b (C1PlusHolderDiffeo.ofContMDiffTwo f)) 1 p)
    (hm : ∀ x, Q.q x (b (p x)) ∈ C x)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|)
    (H : Narrow (Q.inBasis b (C1PlusHolderDiffeo.ofContMDiffTwo f)) r δ γ)
    (hδ : 5 * δ < γ) (U : FlatLift Q f z) (S : FlatLift Q f.symm z)
    (hU : U.proj = B.proj) (hS : S.proj = B.proj)
    (hl : Function.LeftInverse S.F U.F) (hr : Function.RightInverse S.F U.F)
    (D : LiftedStrongArc Q B.proj S.F L) {a : M → ℝ → M}
    (he : ∀ v t, a (B.proj v) t = B.proj (D.arc v t)) (w : W) :
    ∃ G : ℝ × ℝ → W, G 0 = w ∧ Immersed Q C B.proj a G := by
  obtain ⟨F, hF, hi, hT, hπ, _, hd, _⟩ := B.exists_homeo b f U S hU hS hl hr
  have K : CenterJet.Cover (fun x => B.proj (b x)) F f.toEquiv
      (Q.inBasis b (C1PlusHolderDiffeo.ofContMDiffTwo f)) :=
    ⟨B.regular.continuous.comp b.continuous, f.contMDiff.continuous,
      f.symm.contMDiff.continuous, hF.differentiable one_ne_zero,
      hi.differentiable one_ne_zero, hπ, hd⟩
  have hj := K.acceleration (p := p) (B.center_jets b f P hc H hδ F hF hi hπ hd)
  obtain ⟨G, HG, hG, hGi, c, hcg⟩ :=
    exists_surface b hF (K.narrow H) hs (by rw [hc, abs_one]) hf (K.line P) hj (b.symm w)
  refine ⟨b ∘ G, ?_, hG.contDiffAt, hGi,
    B.strong_saturation b HG hT (by linarith) (by positivity) D he,
    c, B.center_plaques b P.norm hm hcg⟩
  rw [Function.comp_apply, HG.origin, b.apply_symm_apply]

/-- Only the center line needs an angular tolerance here. The strong
arc is any projected member of a lifted family with inverse containment. -/
theorem immersed_window (b : Coeff ≃L[ℝ] W) (A : W →L[ℝ] W) (r : Fin 3 → ℝ)
    (hA : ∀ i, A (column b i) = r i • column b i)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|) :
    ∃ ε > (0 : ℝ), ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
      {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)} (hC : InvariantTangentLine 3 f C),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      (∀ x, dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) hC x)
        (antipodes (column b 1)) < ε) →
      ∀ {z : W →L[ℝ] ℝ} (U : FlatLift Q f z) (S : FlatLift Q f.symm z),
      U.proj = B.proj → S.proj = B.proj →
      Function.LeftInverse S.F U.F → Function.RightInverse S.F U.F →
      ∀ {L : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
        (D : LiftedStrongArc Q B.proj S.F L) {a : M → ℝ → M},
      (∀ v t, a (B.proj v) t = B.proj (D.arc v t)) →
      ∀ w : W, ∃ G : ℝ × ℝ → W, G 0 = w ∧ Immersed Q C B.proj a G := by
  obtain ⟨ε, hε, h⟩ := center_tolerance Q b A r hA hs hc hf
  refine ⟨ε, hε, ?_⟩
  intro f C hC hD hE z U S hU hS hl hr L D a he w
  obtain ⟨⟨p, P, hm⟩, d, g, H, hd⟩ := h (C1PlusHolderDiffeo.ofContMDiffTwo f) hC hD hE
  exact B.immersed_at b f P hm hs hc hf H hd U S hU hS hl hr D he w

end FlatQuotient
end
end LedrappierYoung.Vertical
