import TheoremBBridge.Spectrum
import TheoremBBridge.AmbientRank

/-!
# Neutral rank under smooth factors

The exact sequence at exponent zero identifies the discrepancy
of the two multiplicities with the dimension lost by the derivative.
Either centre may be trivial.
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

theorem CenterRank.factor_exact (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    {m k : ℕ} (hm : CenterRank n ν F m) (hk : CenterRank d μ T k) :
    ∀ᵐ z ∂ν, ∃ W : Submodule ℝ (TangentSpace I(n) z),
      (∀ v, v ∈ W ↔ v = 0 ∨ HasRate (tangentNorm n F z v) 0 ∧
        HasRate (tangentNorm n F.symm z v) 0) ∧
      m = k + finrank ℝ (W ⊓ LinearMap.ker (mfderiv I(n) I(d) proj z).toLinearMap :
        Submodule ℝ (TangentSpace I(n) z)) := by
  obtain ⟨a,b,h⟩ := ae_factor_spectrum he hF hFi hf hfi hproj.contMDiff
    (.of_forall (surjective_mfderiv hproj)) hfac
  filter_upwards [h, hm, hp.quasiMeasurePreserving.ae hk] with z hz hu hv
  obtain ⟨P,Q,hP,hQ,hr,_,hd,_⟩ := hz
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
  refine ⟨W,tw,?_⟩
  have heq := hd 0
  rwa [← (hr 0).1, ← (hr 0).2, hu, hv, hW, hV] at heq

theorem CenterRank.factor_le (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    {m k : ℕ} (hm : CenterRank n ν F m) (hk : CenterRank d μ T k) : k ≤ m := by
  obtain ⟨_,_,_,h⟩ :=
    (CenterRank.factor_exact he hp hF hFi hf hfi hproj hfac hm hk).exists
  exact h.symm ▸ Nat.le_add_right _ _

end LedrappierYoung
