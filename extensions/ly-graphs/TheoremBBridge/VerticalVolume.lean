import TheoremBBridge.VerticalGraph

/-!
# Center lift over an absolutely continuous base measure

Two continuous invariant tangent lines with positive, distinct mean
expansions give all three base exponents, both vertical exponents, and
the complete graph spectrum. The graph is the projective center section.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open scoped ContDiff
open RenormalisationCLT.Pesin ErgodicTheory ErgodicTheory.Entropy

section Factor

variable {N M : Type} [MetricSpace N] [ChartedSpace E(5) N] [RiemannianBundle TX(5,N)]
    [MetricSpace M] [ChartedSpace E(3) M] [RiemannianBundle TX(3,M)]
    {proj : N → M} {φ : M → N} {a c : ℝ}
variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) 1 N]
    [IsContinuousRiemannianBundle E(5) TX(5,N)]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [IsManifold I(3) 1 M]
    [IsContinuousRiemannianBundle E(3) TX(3,M)]
    {F : N ≃ᵐ N} {f : M ≃ᵐ M} {ν : Measure N} [IsProbabilityMeasure ν]
    {μ : Measure M} [IsProbabilityMeasure μ]

/-- The projection only needs full differential rank almost everywhere. -/
theorem lift_full_rank (he : Ergodic F ν) (hproj : MeasurePreserving proj ν μ)
    (hφ : MeasurePreserving φ μ ν) (hfac : Function.Semiconj proj F f)
    (hf : ContMDiff I(3) I(3) 1 f) (hi : ContMDiff I(3) I(3) 1 f.symm)
    (hF : ContMDiff I(5) I(5) 1 F) (hFi : ContMDiff I(5) I(5) 1 F.symm)
    (hp : ContMDiff I(5) I(3) 1 proj)
    (hs : ∀ᵐ z ∂ν, Function.Surjective (mfderiv I(5) I(3) proj z))
    (hb : RatesRealized 3 μ f (centerBaseRates a c))
    (hv : ∀ᵐ x ∂μ, CenterVertical F.toEquiv proj (φ x) a c) :
    RatesRealized 5 ν F (centerGraphRates a c (a+2*c)) := by
  have he' := hproj.ergodic_of_ergodic_semiconj he f.measurable hfac
  obtain ⟨_, lam, _, _, _, R⟩ := derivative_splitting (SmoothDynamics.Frame.choose 5 N) he hF hFi
  obtain ⟨_, _, _, _, _, Q⟩ := derivative_splitting (SmoothDynamics.Frame.choose 3 M) he' hf hi
  have S := R.tangent_spectrum hF hFi
  have H := Q.tangent_spectrum hf hi
  have hbase := H.realized_iff.mp hb
  have hsub := S.factor_surjective H he hproj hF hFi hf hi hp hs hfac
  have hl (i : Fin 3) : centerBaseRates a c i ∈ range lam := by
    obtain ⟨j, hj⟩ := hbase (mem_range_self i)
    obtain ⟨m, hm, _⟩ := hsub j
    exact ⟨m, hm.trans hj⟩
  obtain ⟨x, hx, hx'⟩ := ((hφ.quasiMeasurePreserving.ae S.full).and hv).exists
  have hu : verticalRates 5 3 F.toEquiv proj (φ x) ⊆ range lam := by
    rintro r ⟨v, _, hn, hr⟩
    obtain ⟨i, hi'⟩ := (S.rates _ hx).forward v hn
    exact ⟨i, tendsto_nhds_unique hi'.2 hr.2⟩
  rw [hx'.rates] at hu
  apply S.realized_iff.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hl 0
  · exact hu (mem_insert_of_mem _ (mem_singleton _))
  · exact hl 1
  · exact hl 2
  · change -(a+2*c) ∈ _
    rw [show -(a+2*c) = -(a+c)-c by ring]
    exact hu (mem_insert _ _)

end Factor

namespace ProjectiveBundle

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    [MetricSpace N] [ChartedSpace E(5) N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) 1 N]
    [RiemannianBundle TX(5,N)] [IsContinuousRiemannianBundle E(5) TX(5,N)]
    {J : ∀ x : M, TangentSpace I(3) x → N} {proj : N → M}
    {U C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {μ : Measure M} [IsProbabilityMeasure μ] {α : ℝ} {T : N ≃ᵐ N}

/-- The direct replacement for the vertical hypothesis of `RatesRealized.centerLift`.
A given section only has to represent the center line almost everywhere. -/
theorem hvert_of_volume (P : ProjectiveBundle 5 3 proj J)
    (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : lineExponent 3 μ f C < lineExponent 3 μ f U)
    (hT : ContMDiff I(5) I(5) 1 T) (hTi : ContMDiff I(5) I(5) 1 T.symm)
    (hp : ContMDiff I(5) I(3) 1 proj) (h : RayAction 3 T.toEquiv f.toHomeomorph.toEquiv J)
    {φ : M → N} (hφ : ∀ᵐ x ∂μ, ∃ v ∈ C x, v ≠ 0 ∧ J x v = φ x) :
    ∀ᵐ x ∂μ, ∃ s : ℝ, s < -lineExponent 3 μ f U ∧
      verticalRates 5 3 T.toEquiv proj (φ x) =
        {s-lineExponent 3 μ f C, lineExponent 3 μ f U - lineExponent 3 μ f C} := by
  have hb := (center_base_of_lines f he hv hU hC hc ha).1
  filter_upwards [P.center_vertical f hC he hT hTi hp h hc ha hb, hφ] with x hx hx'
  obtain ⟨v, hv, hn, hv'⟩ := hx'
  rw [← hv', ← P.graph_eq (f := f.toHomeomorph.toEquiv) hC hv hn]
  exact hx.hvert hc

/-- All five rates, including the fastest inverse rate `a+2*c`. -/
theorem center_volume (P : ProjectiveBundle 5 3 proj J)
    (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : lineExponent 3 μ f C < lineExponent 3 μ f U)
    (hT : ContMDiff I(5) I(5) 1 T) (hTi : ContMDiff I(5) I(5) 1 T.symm)
    (hp : ContMDiff I(5) I(3) 1 proj) (h : RayAction 3 T.toEquiv f.toHomeomorph.toEquiv J) :
    let a := lineExponent 3 μ f U
    let c := lineExponent 3 μ f C
    let φ := graph (f := f.toHomeomorph.toEquiv) J hC
    let ν := μ.map φ
    Ergodic T ν ∧ MeasurePreserving proj ν μ ∧
    RatesRealized 3 μ f (centerBaseRates a c) ∧ ksEntropy μ f = ((a+c : ℝ) : EReal) ∧
    (∀ᵐ x ∂μ, CenterVertical T.toEquiv proj (φ x) a c) ∧
    RatesRealized 5 ν T (centerGraphRates a c (a+2*c)) := by
  intro a c φ ν
  have hφ : MeasurePreserving φ μ ν :=
    ⟨(P.graph_continuous (f := f.toHomeomorph.toEquiv) hC).measurable, rfl⟩
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hφ.measurable.aemeasurable).mpr inferInstance
  have heT : Ergodic T ν :=
    P.graph_ergodic hC f.holder.1 f.holder_symm.1 h he T.measurable
  have hpr : MeasurePreserving proj ν μ :=
    P.graph_projection (f := f.toHomeomorph.toEquiv) hC hp.continuous μ
  obtain ⟨hb, heq⟩ := center_base_of_lines f he hv hU hC hc ha
  have hver := P.center_vertical f hC he hT hTi hp h hc ha hb
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) TX(3,M) := ⟨g, hg.continuous, hg'⟩
  refine ⟨heT, hpr, hb, heq, hver, ?_⟩
  exact lift_full_rank (f := f.toHomeomorph.toMeasurableEquiv) heT hpr hφ
    (P.semiconj f.holder.1 f.holder_symm.1 h) f.holder.1 f.holder_symm.1 hT hTi hp
    (.of_forall (P.surjective hp)) hb hver

end ProjectiveBundle
end
end LedrappierYoung.Vertical
