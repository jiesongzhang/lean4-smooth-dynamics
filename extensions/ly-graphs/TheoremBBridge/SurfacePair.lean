import TheoremBBridge.SurfaceConstruction
import TheoremDPerturbation

/-!
# The two families of immersed surfaces

The same choice of derivative and line tolerances works for both directions.
Only the observed center line is used in the construction of the curves.
The strong arcs can be chosen using the earlier arc theorem.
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

/-- The given projected family is locally saturated on a surface through
each point of the covering space. -/
def Filled (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)) (a : M → ℝ → M) : Prop :=
  ∀ w : W, ∃ G : ℝ × ℝ → W, G 0 = w ∧ Immersed Q C B.proj a G

def TwinSurfaces (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W) (δ : ℝ) : Prop :=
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
      (∀ (D : LiftedStrongArc Q B.proj S.F (L 2)) {a : M → ℝ → M},
        (∀ v t, a (B.proj v) t = B.proj (D.arc v t)) → Filled Q B (L 1) a) ∧
      (∀ (D : LiftedStrongArc Q B.proj U.F (L 0)) {a : M → ℝ → M},
        (∀ v t, a (B.proj v) t = B.proj (D.arc v t)) → Filled Q B (L 1) a)

set_option maxHeartbeats 1900000 in
omit [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M] in
theorem twin_surfaces (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W)
    (r : Fin 3 → ℝ) (hA : ∀ i, A (column b i) = r i • column b i)
    (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|) :
    ∃ δ > 0, TwinSurfaces Q B b A δ := by
  obtain ⟨ε, hε, h⟩ := B.immersed_window b A.toContinuousLinearMap r hA hs hc hf
  obtain ⟨hA', _, hs', _, hf'⟩ := reverse_data b A r hA hu hs hc hf
  have hc' : revRates r 1 = 1 := by
    change (r 1)⁻¹ = 1
    rw [hc, inv_one]
  obtain ⟨η, hη, hi⟩ := B.immersed_window (reverseBasis b) A.symm.toContinuousLinearMap
    (revRates r) hA' hs' hc' hf'
  obtain ⟨ρ, hρ, hd⟩ := reverse_close Q A η hη
  refine ⟨min ε (min η ρ), lt_min hε (lt_min hη hρ), ?_⟩
  intro f L hL hD hE U S hU hS hl hr
  constructor
  · intro D a ha
    exact h f (hL 1) (fun x => (lt_min_iff.mp (hD x)).1)
      (fun x => (lt_min_iff.mp (hE 1 x)).1) U S hU hS hl hr D ha
  intro D a ha
  have hrev := (hL 1).inverse (T := f.toEquiv) (f.contMDiff.of_le (by decide))
    (f.symm.contMDiff.of_le (by decide))
  refine hi f.symm hrev (hd f (fun x => (lt_min_iff.mp (lt_min_iff.mp (hD x)).2).2))
    ?_ S U hS hU hr hl D ha
  intro x
  rw [column_reverseBasis]
  exact (lt_min_iff.mp (lt_min_iff.mp (hE 1 x)).2).1

variable {Q B} {C U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {a : M → ℝ → M} {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}

omit [FiniteDimensional ℝ W] [BorelSpace M] in
theorem Filled.sheets (h : Filled Q B C a)
    (hC : InvariantTangentLine 3 f C) (hU : InvariantTangentLine 3 f U)
    (D : StrongArcs 3 f a U) (μ : Measure M) [IsProbabilityMeasure μ] :
    HasSheets μ Q C U B.proj a := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) TX(3,M) := ⟨g, hg.continuous, hg'⟩
  unfold HasSheets
  refine (Eventually.of_forall ?_).frequently
  intro x
  obtain ⟨w, rfl⟩ := B.surjective x
  obtain ⟨G, he, H⟩ := h w
  exact ⟨G, congrArg B.proj he, H.sheet (P := B) hC hU D⟩

end ProjectiveModel
end
end LedrappierYoung.Vertical
