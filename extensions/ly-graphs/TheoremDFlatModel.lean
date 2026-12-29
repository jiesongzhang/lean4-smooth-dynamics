import TheoremBBridge.SurfacePair

/-!
# The center graph theorem on a flat quotient

The perturbation supplies all the dynamical objects. In particular, the
two strong families and the two families of immersed surfaces are obtained
simultaneously, before the measure is chosen. The remaining parameters
describe the static flat and projective models.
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

set_option maxHeartbeats 3400000 in
theorem theoremD_flat_model
    (P : ProjectiveModel 5 3 2 proj J) (b : Coeff ≃L[ℝ] W)
    (A : W ≃L[ℝ] W) (hΓ : ∀ p, B.proj p = 0 ↔ B.proj (A p) = 0)
    (r : Fin 3 → ℝ) (hA : ∀ i, A (column b i) = r i • column b i)
    (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|) (κ : ℝ) (hκ : 0 < κ) :
    ∃ ε > (0:ℝ), ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M),
      (∀ p, dist (f (B.proj p)) (B.proj (A p)) < ε) →
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap -
        A.toContinuousLinearMap‖ < ε) →
      ∃ (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        (∀ i x, dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL i) x)
          (antipodes (column b i)) < κ) ∧
        ∃ u s : M → ℝ → M,
        Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) u (L 2)) ∧
        Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) s (L 0)) ∧
        Continuous (fun q : M × ℝ => u q.1 q.2) ∧
        Continuous (fun q : M × ℝ => s q.1 q.2) ∧
        Filled Q B (L 1) u ∧ Filled Q B (L 1) s ∧
        ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L ∧
          (Ergodic f μ → μ ≪ (μH[(3 : ℝ)] : Measure M) →
            (0 < lineExponent 3 μ f (L 1) → P.PositiveConclusion Q μ f hL) ∧
            (lineExponent 3 μ f (L 1) < 0 → P.NegativeConclusion Q μ f hL)) := by
  obtain ⟨d,hd₀,ht⟩ := twin_arcs Q B b A r hA hu hs hc hf
  obtain ⟨t,ht₀,hp₀⟩ := twin_surfaces Q B b A r hA hu hs hc hf
  let δ := min d t
  have hδ : 0 < δ := lt_min hd₀ ht₀
  obtain ⟨g,hg⟩ := B.descends A hΓ
  have hz (p : W) : row b 1 (A p) = row b 1 p := by
    have he := diagonal b A.toContinuousLinearMap (r := r) hA (b.symm p) 1
    rw [b.apply_symm_apply,hc,one_mul] at he
    exact he
  obtain ⟨ρ,hρ,hd⟩ := B.lifts A g (B.regular_descended hg) hg (row b 1) hz
  have hc' : |r 1| = 1 := by rw [hc,abs_one]
  obtain ⟨η,hη,h⟩ := P.theoremD_sheets_window Q b A.toContinuousLinearMap r hA hu hs hc' hf
  obtain ⟨ε,hε,hl⟩ := Q.exists_split b A.toContinuousLinearMap r hA hu hs hc' hf
    (lt_min (lt_min hδ hη) hκ)
  refine ⟨min ρ (min ε (min δ η)),lt_min hρ (lt_min hε (lt_min hδ hη)),?_⟩
  intro f h₀ h₁
  obtain ⟨U,S,hU,hS,hi,hj⟩ := hd f (by
    intro x
    obtain ⟨p,rfl⟩ := B.surjective x
    rw [← hg p]
    exact (lt_min_iff.mp (h₀ p)).1)
  have hD (x) := lt_min_iff.mp (lt_min_iff.mp (h₁ x)).2
  obtain ⟨L,hL,hE₀,hw⟩ := hl f (fun x => (hD x).1)
  have hE (i x) := (lt_min_iff.mp (hE₀ i x)).1
  have hD' (x) := lt_min_iff.mp (lt_min_iff.mp (hD x).2).1
  have hE' (i x) := lt_min_iff.mp (lt_min_iff.mp (hE i x)).1
  obtain ⟨⟨Du⟩,⟨Ds⟩⟩ := ht f hL (fun x => (hD' x).1)
    (fun i x => (hE' i x).1) U S hU hS hi hj
  obtain ⟨hpu,hps⟩ := hp₀ f hL (fun x => (hD' x).2)
    (fun i x => (hE' i x).2) U S hU hS hi hj
  obtain ⟨u,⟨D⟩,cu,hu'⟩ := B.projected_arcs Du (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
    (by rw [← hS]; exact S.cover)
  obtain ⟨s,⟨E⟩,cs,hs'⟩ := B.projected_arcs Ds (f := C1PlusHolderDiffeo.ofContMDiffTwo f.symm)
    (by rw [← hU]; exact U.cover)
  have Fu := hpu Du hu'
  have Fs := hps Ds hs'
  refine ⟨L,hL,fun i x => (lt_min_iff.mp (hE₀ i x)).2,u,s,⟨D⟩,⟨E⟩,cu,cs,Fu,Fs,fun μ _ => ⟨hw μ,?_⟩⟩
  intro he hv
  obtain ⟨hp,hn⟩ := h f hL (fun x => (lt_min_iff.mp (hD x).2).2)
    (fun i x => (lt_min_iff.mp (hE i x)).2) μ he hv
  constructor
  · intro hpos
    apply hp hpos u D cu U
    rw [hU]
    exact Fu.sheets (hL 1) (hL 2) D μ
  intro hneg
  have hrev (i) := (hL i).inverse (T := f.toEquiv) (f.contMDiff.of_le (by decide))
    (f.symm.contMDiff.of_le (by decide))
  apply hn hneg s E cs S
  rw [hS]
  exact Fs.sheets (hrev 1) (hrev 0) E μ

end ProjectiveModel
end
end LedrappierYoung.Vertical
