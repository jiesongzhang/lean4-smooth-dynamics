import TheoremBBridge.SpectrumExcessRank

/-!
# Detecting a vertical zero exponent by the ambient ranks

This test uses actual nonzero vertical vectors and the forward
Lyapunov limit. It is independent of the choice of a horizontal
complement.
-/

open MeasureTheory Manifold Bundle Set Filter Module
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {n d : ℕ} {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y] [RiemannianBundle TX(n,Y)]
    [IsContinuousRiemannianBundle V(n) TX(n,Y)]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν]
    {F : Y ≃ᵐ Y} {T : X ≃ᵐ X} {proj : Y → X}

theorem CenterRank.vertical_zero_iff (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    {m k : ℕ} (hm : CenterRank n ν F m) (hk : CenterRank d μ T k) :
    ∀ᵐ z ∂ν, 0 ∈ verticalRates n d F.toEquiv proj z ↔ k < m := by
  obtain ⟨a,b,h⟩ := ae_factor_spectrum he hF hFi hf hfi hproj.contMDiff
    (.of_forall (surjective_mfderiv hproj)) hfac
  filter_upwards [h, hm, hp.quasiMeasurePreserving.ae hk] with z hz hu hv
  obtain ⟨P,Q,hP,hQ,hr,_,_,hv₀,_⟩ := hz
  obtain ⟨W,hW,tw⟩ := hu
  obtain ⟨V,hV,tv⟩ := hv
  have hu : P 0 = W := by
    ext v
    rw [hP.test, neg_zero, tw]
    rfl
  have hv : Q 0 = V := by
    ext v
    rw [hQ.test, neg_zero, tv]
    rfl
  have h₀ := hr 0
  rw [hu, hv, hW, hV] at h₀
  rw [hv₀, h₀.1, h₀.2]
  rfl

end LedrappierYoung
