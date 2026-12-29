import TheoremBBridge.SlopeUnstableBack
import TheoremBBridge.SlopeUnstableField
import TheoremBBridge.LiftedStrongArc

/-!
# The complete unit-speed arc in the covering space

Implement the signed length parameter in the physical frame. Equality
of graph displacements implies equality of parameters and therefore
independence of the projected arc from the chosen lift.
-/

open MeasureTheory Manifold Bundle Filter Set
open scoped Topology Manifold ContDiff
open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.StrongArc.Cone.Backward

namespace LedrappierYoung.Vertical.FlatQuotient

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M W : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [AddCommGroup M] {Q : SmoothFrame 3 M W}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

theorem of_length (B : FlatQuotient Q) (b : Coeff ≃L[ℝ] W)
    {ρ a K : ℝ} {F : Coeff ≃ₜ Coeff} (H : Bounds (diff F) ρ a K)
    (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm) (G : W → W)
    (hs : ∀ x, b (F.symm x) = G (b x))
    (ht : ∀ x, Q.q (B.proj (b x)) (b (field H hF x)) ∈ L (B.proj (b x)))
    (hD : ∀ x, ‖b (fderiv ℝ F.symm x (field H hF x))‖ ≤ ‖b (field H hF x)‖)
    (hd : ∀ x y, B.proj (b x) = B.proj (b y) → ∀ s, graph H x s - x = graph H y s - y) :
    Nonempty (LiftedStrongArc Q B.proj G L) := by
  obtain ⟨u, hc, h0, hm, hu, hn, he⟩ := length_arc b H hF
  let c := fun x => graph H x ∘ u x
  let arc := fun p => ⇑b ∘ c (b.symm p)
  have hdc (x : Coeff) (s : ℝ) : HasDerivAt (c x)
      (deriv (u x) s • field H hF (c x s)) s :=
    (graph_deriv H hF x _).scomp s ((hu x).differentiable one_ne_zero s).hasDerivAt
  have ha (p : W) (s : ℝ) : deriv (arc p) s = b (deriv (c (b.symm p)) s) :=
    (b.hasFDerivAt.comp_hasDerivAt s (hdc (b.symm p) s).differentiableAt.hasDerivAt).deriv
  refine ⟨⟨arc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h : Continuous fun p : W × ℝ => b.symm p.1 := b.symm.continuous.comp continuous_fst
    exact b.continuous.comp ((graph_continuous H).comp₂ h (hc.comp₂ h continuous_snd))
  · intro p
    simp [arc, c, h0, graph_zero]
  · intro p
    exact b.contDiff.comp ((graph_C1 H hF _).comp (hu _))
  · intro p s
    rw [ha]
    exact hn _ _
  · intro p s
    rw [ha, (hdc _ _).deriv, map_smul, map_smul]
    exact (L _).smul_mem _ (ht _)
  · intro p s t h
    have hw := congrFun (b.injective h) 2
    change graph H (b.symm p) (u (b.symm p) s) 2 =
      graph H (b.symm p) (u (b.symm p) t) 2 at hw
    rw [graph_height, graph_height] at hw
    exact (hm _).injective (add_left_cancel hw)
  · intro p q hpq s
    have hh := hd (b.symm p) (b.symm q) (by simpa using hpq)
    have hv := he _ _ hh
    have hw := congrArg (fun x => B.proj (b x)) (hh (u (b.symm q) s))
    simp only [map_sub, b.apply_symm_apply, hpq, sub_left_inj] at hw
    change B.proj (b (graph H (b.symm p) (u (b.symm p) s))) = _
    rw [hv]
    exact hw
  · intro p s
    obtain ⟨t, hle, ht'⟩ := length_back b H hF hi u h0 hm hu hn hD (b.symm p) s
    refine ⟨t, hle, ?_⟩
    have hp : b.symm (G p) = F.symm (b.symm p) := by
      apply b.injective
      rw [hs, b.apply_symm_apply, b.apply_symm_apply]
    simp only [arc, c, Function.comp_apply, ← hs, hp, ht']

end
end LedrappierYoung.Vertical.FlatQuotient
