import TheoremBBridge.ArcWindow
import TheoremBBridge.VerticalSurfaces

/-!
# Joining the positive and negative strong arcs to the center graph

All constructions are performed before the choice of measure.
The remaining local surface hypothesis only uses the base manifold.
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

variable [AddCommGroup M] (B : FlatQuotient Q)

/-- A uniform perturbation threshold for both lifted strong curves. -/
def TwinArcs (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W) (δ : ℝ) : Prop :=
  ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    (hL : ∀ i, InvariantTangentLine 3 f (L i)),
    (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap -
        A.toContinuousLinearMap‖ < δ) →
    (∀ i x, dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL i) x)
        (antipodes (column b i)) < δ) →
    ∀ (U : FlatLift Q f (row b 1)) (S : FlatLift Q f.symm (row b 1)),
      U.proj = B.proj → S.proj = B.proj → Function.LeftInverse S.F U.F →
        Function.RightInverse S.F U.F →
      Nonempty (LiftedStrongArc Q B.proj S.F (L 2)) ∧
      Nonempty (LiftedStrongArc Q B.proj U.F (L 0))

set_option maxHeartbeats 2600000 in
theorem theoremD_of_twin
    (P : ProjectiveModel 5 3 2 proj J) (b : Coeff ≃L[ℝ] W)
    (A : W ≃L[ℝ] W) (hΓ : ∀ p, B.proj p = 0 ↔ B.proj (A p) = 0)
    (r : Fin 3 → ℝ) (hA : ∀ i, A (column b i) = r i • column b i)
    (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|)
    (htwin : ∃ δ > 0, TwinArcs Q B b A δ) :
    ∃ ε > (0:ℝ), ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M),
      (∀ p, dist (f (B.proj p)) (B.proj (A p)) < ε) →
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap -
        A.toContinuousLinearMap‖ < ε) →
      ∃ (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        ∃ u s : M → ℝ → M,
        Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) u (L 2)) ∧
        Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) s (L 0)) ∧
        Continuous (fun q : M × ℝ => u q.1 q.2) ∧
        Continuous (fun q : M × ℝ => s q.1 q.2) ∧
        ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L ∧
          (Ergodic f μ → μ ≪ (μH[(3 : ℝ)] : Measure M) →
            (0 < lineExponent 3 μ f (L 1) → HasBaseSurfaces μ Q (L 1) u →
              P.PositiveConclusion Q μ f hL) ∧
            (lineExponent 3 μ f (L 1) < 0 → HasBaseSurfaces μ Q (L 1) s →
              P.NegativeConclusion Q μ f hL)) := by
  obtain ⟨δ,hδ,ht⟩ := htwin
  obtain ⟨g,hg⟩ := B.descends A hΓ
  have hz (p : W) : row b 1 (A p) = row b 1 p := by
    have he := diagonal b A.toContinuousLinearMap (r := r) hA (b.symm p) 1
    rw [b.apply_symm_apply,hc,one_mul] at he
    exact he
  obtain ⟨ρ,hρ,hd⟩ := B.lifts A g (B.regular_descended hg) hg (row b 1) hz
  have hc' : |r 1| = 1 := by rw [hc,abs_one]
  obtain ⟨η,hη,h⟩ := P.theoremD_sheets_window Q b A.toContinuousLinearMap r hA hu hs hc' hf
  obtain ⟨ε,hε,hl⟩ := Q.exists_split b A.toContinuousLinearMap r hA hu hs hc' hf
    (lt_min hδ hη)
  refine ⟨min ρ (min ε (min δ η)),lt_min hρ (lt_min hε (lt_min hδ hη)),?_⟩
  intro f h₀ h₁
  obtain ⟨U,S,hU,hS,hi,hj⟩ := hd f (by
    intro x
    obtain ⟨p,rfl⟩ := B.surjective x
    rw [← hg p]
    exact (lt_min_iff.mp (h₀ p)).1)
  have hD (x) := lt_min_iff.mp (lt_min_iff.mp (h₁ x)).2
  obtain ⟨L,hL,hE,hw⟩ := hl f (fun x => (hD x).1)
  obtain ⟨⟨Du⟩,⟨Ds⟩⟩ := ht f hL (fun x => (lt_min_iff.mp (hD x).2).1)
    (fun i x => (lt_min_iff.mp (hE i x)).1) U S hU hS hi hj
  obtain ⟨u,⟨D⟩,cu,_⟩ := B.projected_arcs Du (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
    (by rw [← hS]; exact S.cover)
  obtain ⟨s,⟨E⟩,cs,_⟩ := B.projected_arcs Ds (f := C1PlusHolderDiffeo.ofContMDiffTwo f.symm)
    (by rw [← hU]; exact U.cover)
  refine ⟨L,hL,u,s,⟨D⟩,⟨E⟩,cu,cs,fun μ _ => ⟨hw μ,?_⟩⟩
  intro he hv
  obtain ⟨hp,hn⟩ := h f hL (fun x => (lt_min_iff.mp (hD x).2).2)
    (fun i x => (lt_min_iff.mp (hE i x)).2) μ he hv
  constructor
  · intro hpos H
    apply hp hpos u D cu U
    rw [hU]
    exact H.sheets B (hL 1) (hL 2) D
  intro hneg H
  have hrev (i) := (hL i).inverse (T := f.toEquiv) (f.contMDiff.of_le (by decide))
    (f.symm.contMDiff.of_le (by decide))
  apply hn hneg s E cs S
  rw [hS]
  exact H.sheets B (hrev 1) (hrev 0) E

end ProjectiveModel
end
end LedrappierYoung.Vertical
