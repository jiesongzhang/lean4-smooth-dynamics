import TheoremDAutomatic
import TheoremBBridge.VerticalSheet

/-!
# Local sheets near the linear model

The perturbation tolerance is fixed in the ambient frame. The two
time directions do not prescribe coordinates on the supplied sheets.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking
open ProjectiveBundle

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    [MetricSpace N] [ChartedSpace E(5) N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) ∞ N]
    [RiemannianBundle TX(5,N)] [IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5,N)]
    [IsRiemannianManifold I(5) N]
    {J : ∀ x : M, TangentSpace I(3) x → N} {proj : N → M}
    {μ : Measure M} [IsProbabilityMeasure μ] {β t : ℝ}

open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc

namespace ProjectiveModel

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : SmoothFrame 3 M W)
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

variable [FiniteDimensional ℝ W] {arc : M → ℝ → M}
    {z : W →L[ℝ] ℝ}

open LedrappierYoung.StrongArc.Cone

def SheetConclusion
    (P : ProjectiveModel 5 3 2 proj J) (μ : Measure M) [IsProbabilityMeasure μ]
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (b : Coeff ≃L[ℝ] W) : Prop :=
    (0 < lineExponent 3 μ f (L 1) →
      ∀ (arc : M → ℝ → M), StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) arc (L 2) →
      Continuous (fun q : M × ℝ => arc q.1 q.2) →
      ∀ A : FlatLift Q f (row b 1),
        HasSheets μ Q (L 1) (L 2) A.proj arc →
      P.PositiveConclusion Q μ f hL) ∧
    (lineExponent 3 μ f (L 1) < 0 →
      ∀ (arc : M → ℝ → M), StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) arc (L 0) →
      Continuous (fun q : M × ℝ => arc q.1 q.2) →
      ∀ A : FlatLift Q f.symm (row b 1),
        HasSheets μ Q (L 1) (L 0) A.proj arc →
      P.NegativeConclusion Q μ f hL)

set_option maxHeartbeats 1800000 in
theorem theoremD_sheets
    (P : ProjectiveModel 5 3 2 proj J) (b : Coeff ≃L[ℝ] W)
    (A : W →L[ℝ] W) (r : Fin 3 → ℝ)
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|) :
    ∃ ε > 0, ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      ∃ (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L ∧
          (Ergodic f μ → μ ≪ (μH[(3 : ℝ)] : Measure M) →
            P.SheetConclusion Q μ f hL b) := by
  obtain ⟨hs',hc',hf'⟩ := model_lengths b A hA hu hs hc hf
  obtain ⟨η,hη,h⟩ := P.theoremD_window Q A (column b) hs' hc' hf' (row b 1) (by simp)
  obtain ⟨δ,hδ,h₀⟩ := row_cone Q b 0 (by decide)
  obtain ⟨γ,hγ,h₂⟩ := row_cone Q b 2 (by decide)
  obtain ⟨ε,hε,hl⟩ := Q.exists_split b A r hA hu hs hc hf (lt_min hη (lt_min hδ hγ))
  refine ⟨min ε η,lt_min hε hη,?_⟩
  intro f hD
  obtain ⟨L,hL,hE,hw⟩ := hl f (fun x => (lt_min_iff.mp (hD x)).1)
  refine ⟨L,hL,fun μ _ => ⟨hw μ,?_⟩⟩
  intro he hv
  obtain ⟨hz,hpos,hneg⟩ := h f hL (fun x => (lt_min_iff.mp (hD x)).2)
    (fun i x => (lt_min_iff.mp (hE i x)).1) μ he hv
  constructor
  · intro hsign arc D harc F hd
    obtain ⟨hu',hct,hut⟩ := h₂ f hL
      (fun i x => (lt_min_iff.mp (lt_min_iff.mp (hE i x)).2).2)
    have hg := hd.disks (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
      F.regular.continuous (hL 1) (hL 2) hz hu' hct hut
    exact hpos hsign arc D harc F
      (hg.immersed (L := F) (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
        (hL 1) (hL 2) D hz hu' hct hut)
  intro hsign arc D harc F hd
  obtain ⟨hu',hct,hut⟩ := h₀ f hL
    (fun i x => (lt_min_iff.mp (lt_min_iff.mp (hE i x)).2).1)
  have hg := hd.disks (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
    F.regular.continuous (hL 1) (hL 0) hz hu' hct hut
  have hi (i) := (hL i).inverse (T := f.toEquiv) (f.contMDiff.of_le (by decide))
    (f.symm.contMDiff.of_le (by decide))
  exact hneg hsign arc D harc F
    (hg.immersed (L := F) (f := C1PlusHolderDiffeo.ofContMDiffTwo f.symm)
      (hi 1) (hi 0) D hz hu' hct hut)

end ProjectiveModel
end
end LedrappierYoung.Vertical
