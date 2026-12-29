import TheoremBBridge.AmbientRelativeCompare

/-!
# Vertical estimates on positive patches

The estimate is applied at a support point of the restricted probability.
This puts no measurable selection requirement on the local coordinates.
-/

open MeasureTheory Set Metric Filter Bundle Manifold
open InvariantGraphs.TwoSided.Counting SmoothDynamics.Frame
open scoped Topology NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {n d m : ℕ} {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y]
    [RiemannianBundle TX(n,Y)]
    [MetricSpace X] [MeasurableSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)]

noncomputable section


variable [BorelSpace Y] [CompactSpace Y] [BorelSpace X] [CompactSpace X]
    [IsContinuousRiemannianBundle V(n) TX(n,Y)] [IsRiemannianManifold I(n) Y]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {F : Y ≃ᵐ Y} {proj : Y → X} {ν : Measure Y}

theorem relative_patch
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hproj : ContMDiff I(n) I(d) 1 proj)
    (h : ∃ a > 0, ∀ S : Set Y, MeasurableSet S → 0 < ν S →
      ∃ᶠ l : ℕ in atTop, ∃ z ∈ S, ∃ (p : TangentSpace I(n) z →L[ℝ] V(m)) (C : ℝ),
        0 < C ∧ ∀ v, ‖v‖ ≤ C * (‖p v‖ + ‖mfderiv I(n) I(d) proj z v‖) +
          scale (-a) l * max (tangentNorm n F z v l) (tangentNorm n F.symm z v l)) :
    RelativePatch proj ν F.toEquiv m := by
  classical
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨_,_,_,P⟩ := choose_metric_patches (d := n) (X := Y)
  obtain ⟨_,_,_,Q⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨D,hD,h₀⟩ := P.frame_dist
  obtain ⟨B,hB,h₁⟩ := P.frame_image Q
  obtain ⟨K,hK,h₂⟩ := P.frame_image P
  refine ⟨a/2,half_pos ha,?_⟩
  intro S hS hs
  let E := (ν.restrict S).support
  have hE : MeasurableSet E := Measure.isClosed_support.measurableSet
  have hpos : 0 < ν (E ∩ S) := by
    rw [←Measure.restrict_apply hE]
    refine lt_of_lt_of_le (show 0 < (ν.restrict S) univ by simpa using hs) ?_
    apply measure_mono_ae
    filter_upwards [Measure.support_mem_ae] with _ hx _
    exact hx
  refine ((h _ (hE.inter hS) hpos).and_eventually
    (eventually_mul_scale_lt (show 0 < 2 * D * K by positivity)
      (neg_lt_neg (half_lt_self ha)))).mono ?_
  rintro l ⟨⟨z,hz,p,C,hC,hl⟩,hl'⟩
  obtain ⟨O,f,hO,hzo,hf,hf',hbound⟩ := frame_compare hD hB hK h₀ h₁ h₂ hF hFi hproj p
    hC (scale_pos _ _) hl
  have hp := (Measure.mem_support_iff_forall z).mp hz.1 _ (hO.mem_nhds hzo)
  rw [Measure.restrict_apply hO.measurableSet,inter_comm] at hp
  refine ⟨O,O.piecewise f (fun _ => 0),2*D*C*(B+1),hO.measurableSet,hp,
    hf.measurable_piecewise continuous_zero.continuousOn hO.measurableSet,?_,by positivity,?_⟩
  · intro x hx
    rw [piecewise_eq_of_mem _ _ _ hx]
    exact hf' _ hx
  intro x hx y hy
  rw [piecewise_eq_of_mem _ _ _ hx,piecewise_eq_of_mem _ _ _ hy]
  exact (hbound x hx y hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl'.le
    (le_max_of_le_left dist_nonneg)))

end
end LedrappierYoung
