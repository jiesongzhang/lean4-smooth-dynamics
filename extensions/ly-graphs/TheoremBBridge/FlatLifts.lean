import TheoremBBridge.FlatQuotient

/-!
# Forward and inverse lifts over a fixed linear automorphism

If the displacement of f from the model is v on the base, use
F(q) = A q + v(π q) and G(q) = A⁻¹(q - v(f⁻¹(π q))).
The same bound on the height of v works in both directions.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.CenterArc
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup M]

namespace FlatQuotient

variable {Q : SmoothFrame 3 M V} (B : FlatQuotient Q) [CompactSpace M]

set_option maxHeartbeats 1400000 in
theorem lifts (A : V ≃L[ℝ] V) (g : M ≃ M) (hg : ContMDiff I(3) I(3) 1 g)
    (hA : Function.Semiconj B.proj A g) (z : V →L[ℝ] ℝ) (hz : ∀ p, z (A p) = z p) :
    ∃ δ > (0:ℝ), ∀ f : M ≃ₘ^2⟮I(3), I(3)⟯ M, (∀ x, dist (f x) (g x) < δ) →
      ∃ (U : FlatLift Q f z) (S : FlatLift Q f.symm z),
        U.proj = B.proj ∧ S.proj = B.proj ∧ Function.LeftInverse S.F U.F ∧
          Function.RightInverse S.F U.F := by
  obtain ⟨δ,hδ,hd⟩ := B.displacement g hg
  refine ⟨δ,hδ,?_⟩
  intro f h
  obtain ⟨v,hv,hproj⟩ := hd f (f.contMDiff.of_le (by decide)) h
  let F (p : V) := A p + v (B.proj p)
  let G (p : V) := A.symm (p - v (f.symm (B.proj p)))
  have hf : Function.Semiconj B.proj F f := by
    intro p
    unfold F
    rw [map_add, hA p, hproj]
    exact add_sub_cancel _ _
  have hi : Function.Semiconj B.proj G f.symm := by
    intro p
    apply g.injective
    rw [← hA (G p)]
    unfold G
    rw [A.apply_symm_apply, map_sub, hproj, f.apply_symm_apply]
    exact sub_sub_cancel _ _
  have h₁ : ContDiff ℝ 1 F := by
    exact A.contDiff.add (contMDiff_iff_contDiff.mp (hv.comp B.regular))
  have h₂ : ContDiff ℝ 1 G := by
    have hs : ContMDiff I(3) I(3) 1 f.symm := f.symm.contMDiff.of_le (by decide)
    exact A.symm.contDiff.comp (contDiff_id.sub
      (contMDiff_iff_contDiff.mp ((hv.comp hs).comp B.regular)))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (z.continuous.comp hv.continuous).continuousOn
  have hh (x) : |z (v x)| ≤ C := hC x (mem_univ _)
  have hz' (q : V) : z (A.symm q) = z q := (hz _).symm.trans (by rw [A.apply_symm_apply])
  refine ⟨⟨B.proj, B.regular, B.differential, F, h₁, hf, C, ?_⟩,
          ⟨B.proj, B.regular, B.differential, G, h₂, hi, C, ?_⟩, rfl, rfl, ?_, ?_⟩
  · intro p
    unfold F
    rw [map_add, hz, add_sub_cancel_left]
    exact hh _
  · intro p
    unfold G
    rw [hz', map_sub, sub_right_comm, sub_self, zero_sub, abs_neg]
    exact hh _
  · change Function.LeftInverse G F
    intro p
    unfold G
    rw [hf p, f.symm_apply_apply]
    unfold F
    rw [add_sub_cancel_right, A.symm_apply_apply]
  · change Function.RightInverse G F
    intro p
    unfold F
    rw [hi p]
    unfold G
    rw [A.apply_symm_apply, sub_add_cancel]

end FlatQuotient
end
end LedrappierYoung.Vertical
