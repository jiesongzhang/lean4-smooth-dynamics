import TheoremBBridge.SpectrumExcessAlgebra
import TheoremBBridge.SpectrumExcessRank
import TheoremBBridge.SpectrumExcessTangent

/-!
# Tangent lower bound with exactly the excess neutral coordinates

At almost every centre a fixed linear map of rank at most the excess
neutral multiplicity supplements the derivative of the factor map.
The estimate holds for all vectors at the same arbitrarily large times.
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

/-- The observation and its distortion constant are fixed at a typical point. -/
theorem excess_bound_ae (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    {m k : ℕ} (hm : CenterRank n ν F m) (hk : CenterRank d μ T k) :
    ∃ a > 0, ∀ᵐ z ∂ν, ∃ (p : TangentSpace I(n) z →L[ℝ] V(m-k)) (C : ℝ),
      0 < C ∧ ∃ᶠ l : ℕ in atTop, ∀ v,
        ‖v‖ ≤ C * (‖p v‖ + ‖mfderiv I(n) I(d) proj z v‖) +
          scale (-a) l * max (tangentNorm n F z v l) (tangentNorm n F.symm z v l) := by
  obtain ⟨a,ha,h⟩ := Excess.tangent_midpoint he hF hFi
  refine ⟨a/2,by positivity,?_⟩
  filter_upwards [h, CenterRank.factor_exact he hp hF hFi hf hfi hproj hfac hm hk] with z hz hx
  obtain ⟨W,hw,hr⟩ := hx
  let D := mfderiv I(n) I(d) proj z
  have hd : finrank ℝ (W ⊓ LinearMap.ker D.toLinearMap :
      Submodule ℝ (TangentSpace I(n) z)) = m-k := by
    rw [hr, Nat.add_sub_cancel_left]
  obtain ⟨p,C,hC,hp⟩ := Excess.detect W D hd
  refine ⟨p,C,hC,(hz.and_eventually (Excess.absorb hC ha)).mono fun l hl v => ?_⟩
  obtain ⟨w,hw',hb⟩ := hl.1 W hw v
  refine (hp v w hw').trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left hb hC.le).trans ?_))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl.2 (le_max_of_le_left (norm_nonneg _))

/-- Every set of positive measure contains admissible centres at arbitrarily large times. -/
theorem excess_bound (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    {m k : ℕ} (hm : CenterRank n ν F m) (hk : CenterRank d μ T k) :
    ∃ a > 0, ∀ S : Set Y, MeasurableSet S → 0 < ν S →
      ∃ᶠ l : ℕ in atTop, ∃ z ∈ S, ∃ (p : TangentSpace I(n) z →L[ℝ] V(m-k)) (C : ℝ),
        0 < C ∧ ∀ v, ‖v‖ ≤ C * (‖p v‖ + ‖mfderiv I(n) I(d) proj z v‖) +
          scale (-a) l * max (tangentNorm n F z v l) (tangentNorm n F.symm z v l) := by
  obtain ⟨a,ha,h⟩ := excess_bound_ae he hp hF hFi hf hfi hproj hfac hm hk
  refine ⟨a,ha,fun S _ hs => ?_⟩
  obtain ⟨z,hz,p,C,hC,hp⟩ := ((frequently_ae_mem_iff.mpr hs.ne').and_eventually h).exists
  exact hp.mono fun _ hl => ⟨z,hz,p,C,hC,hl⟩

end LedrappierYoung
