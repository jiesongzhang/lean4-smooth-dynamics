import TheoremDProduct
import TheoremBBridge.CLFlat

/-!
# Theorem D with the center foliation of the product

The same splitting is used throughout, including the strong arcs, both
families of immersed surfaces, the invariant center circles and the
dimension formulas. All geometric choices precede the probability.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open scoped Topology Manifold ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.RealPlane

namespace LedrappierYoung.Vertical
noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

open FlatTorus ProjectiveModel

private theorem center_period_length : ‖column periods 1‖ = 1 := by
  change ‖(PiLp.single 2 1 (1 : ℝ) : E(3))‖ = 1
  rw [PiLp.norm_single,norm_one]

private theorem center_translation {b : Coeff ≃L[ℝ] E(3)}
    (hb : column b 1 = ‖column periods 1‖⁻¹ • column periods 1) (t : ℝ) :
    b (Pi.single 1 t) = periods (Pi.single 1 t) := by
  have he : Pi.single 1 t = t • (Pi.single 1 1 : Coeff) := by
    ext i
    by_cases h : i = 1
    · subst i; simp
    simp [Pi.single_eq_of_ne h]
  rw [he,map_smul,map_smul]
  change t • column b 1 = t • column periods 1
  rw [hb,center_period_length,inv_one,one_smul]

set_option maxHeartbeats 4900000 in
theorem theoremD_center_circles (A : HyperbolicBlock) :
    ∃ ε > (0 : ℝ), ∀ f : Space ≃ₘ^2⟮I(3), I(3)⟯ Space, Near A f ε →
      ∃ (L : Fin 3 → ∀ x : Space, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        (∃ E, Nonempty (LineFrame FlatTorus.frame (C1PlusHolderDiffeo.ofContMDiffTwo f) E L)) ∧
        (∃ c, CenterCircles FlatTorus.frame f.toEquiv (L 1) 1 c ∧
          Center.Straightens FlatTorus.proj periods f.toEquiv (product A).toEquiv c) ∧
        (∃ u s : Space → ℝ → Space,
          Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) u (L 2)) ∧
          Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) s (L 0)) ∧
          Continuous (fun q : Space × ℝ => u q.1 q.2) ∧
          Continuous (fun q : Space × ℝ => s q.1 q.2) ∧
          Filled FlatTorus.frame cover (L 1) u ∧ Filled FlatTorus.frame cover (L 1) s) ∧
        ∀ (μ : Measure Space) [IsProbabilityMeasure μ], RateWindow μ f L ∧
          (Ergodic f μ → μ ≪ (μH[(3 : ℝ)] : Measure Space) →
            (0 < lineExponent 3 μ f (L 1) → torus_projective.PositiveConclusion FlatTorus.frame μ f hL) ∧
            (lineExponent 3 μ f (L 1) < 0 → torus_projective.NegativeConclusion FlatTorus.frame μ f hL)) := by
  obtain ⟨hΓ,b,r,hA,hu,hs,hc,hf,hb,ax⟩ := A.model_with_axis periods cover.proj proj_period
  rw [center_period_length] at ax
  obtain ⟨δ,hδ,hc'⟩ := cover.center_circles b (A.model periods) hΓ r hA hs hc hf ax
  obtain ⟨ε,hε,h⟩ := torus_projective.theoremD_flat_model FlatTorus.frame cover b (A.model periods)
    hΓ r hA hu hs hc hf δ hδ
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro f hnear
  obtain ⟨h₀,h₁⟩ := (near_iff A f _).mp hnear
  obtain ⟨L,hL,hE,u,s,Du,Ds,cu,cs,Fu,Fs,H⟩ :=
    h f (fun x => (lt_min_iff.mp (h₀ x)).1) (fun x => (lt_min_iff.mp (h₁ x)).1)
  obtain ⟨c,g,hc',hg,D,hd,hD⟩ := hc' f (hL 1) (fun x => (lt_min_iff.mp (h₀ x)).2)
    (fun x => (lt_min_iff.mp (h₁ x)).2) (hE 1)
  have he (x : Space) : g x = product A x := by
    obtain ⟨w,rfl⟩ := surjective_proj x
    exact (hg w).symm.trans (product_proj A w).symm
  refine ⟨L,hL,?_,⟨c,hc',D,?_,?_⟩,⟨u,s,Du,Ds,cu,cs,Fu,Fs⟩,H⟩
  · have hw := (H (Measure.dirac (0 : Space))).1
    exact FlatTorus.frame.exists_lineFrame (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
      hL hw.hs (fun x => (hw.hu x).le) hw.hsep
  · intro x t
    have ht := hd x t
    rw [center_translation hb] at ht
    exact ht
  intro x
  obtain ⟨t,ht⟩ := hD x
  refine ⟨t,?_⟩
  rw [he,center_translation hb] at ht
  exact ht

end
end LedrappierYoung.Vertical
