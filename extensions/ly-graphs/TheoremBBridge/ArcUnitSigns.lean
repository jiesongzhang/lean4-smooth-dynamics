import TheoremBBridge.ArcUnitGeometry

/-!
# The choice of time direction in the signed arclength formula

The backward case uses the original center line and the original stable
direction. In either case one exponent strictly inside the gap is enough
to pass from the intrinsic formulation to a statement without a cutoff.
-/

open Set Filter MeasureTheory Manifold Bundle
open RenormalisationCLT.Pesin LedrappierYoung.Vertical
open scoped Topology ContDiff InnerProductSpace Manifold

namespace LedrappierYoung.StrongArc.SmoothFrame

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,E)

variable {M W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [FiniteDimensional ℝ W] [ConnectedSpace M] [IsRiemannianManifold I M]
    {μ : Measure M} [IsProbabilityMeasure μ]
    (Q : SmoothFrame 3 M W) (f : M ≃ₘ^2⟮I,I⟯ M)
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I x)}

set_option maxHeartbeats 900000 in
private theorem length_of_gap (he : Ergodic f μ)
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (ha : 2 * lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2)) :
    let c := lineExponent 3 μ f (L 1)
    let a := lineExponent 3 μ f (L 2)
    (∀ᵐ x ∂μ, TendstoLocallyUniformlyOn
      (fun r t => Real.log (arcAngleOsc f.toEquiv t
        (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) / Real.log r)
      (fun _ => 1 - c/a) (𝓝[>] 0) (Ioo c a)) →
    ∀ γ : M → ℝ → M, StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) γ (L 2) →
      ∀ᵐ x ∂μ, ∀ v : M → W, (∀ y, ‖v y‖ = 1 ∧ Q.q y (v y) ∈ L 1 y) →
        (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < arcLengthOsc γ v x r) ∧
          Tendsto (fun r => Real.log (arcLengthOsc γ v x r) / Real.log r)
            (𝓝[>] 0) (𝓝 (1 - c/a)) := by
  intro c a hang γ D
  have hca : c < a := by unfold c a; linarith
  have hκ : 0 < 1 - c/a := sub_pos.mpr ((div_lt_one (hc.trans hca)).mpr hca)
  obtain ⟨t,hct,hta⟩ := exists_between hca
  refine Q.ae_arc_length (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
    he f.contMDiff hL hs hu hsep D (hc.trans hct) hct hta hκ ?_
  filter_upwards [hang] with x hx
  exact hx.tendsto_at (a := t) ⟨hct,hta⟩

set_option maxHeartbeats 1800000 in
theorem arc_length_of_intrinsic (he : Ergodic f μ)
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hw : RateWindow μ f L) (hn : lineExponent 3 μ f (L 1) ≠ 0) :
    let χ := lineExponent 3 μ f (L 1)
    let c := |χ|
    let a := if 0 < χ then lineExponent 3 μ f (L 2) else |lineExponent 3 μ f (L 0)|
    let T := if 0 < χ then f else f.symm
    let i : Fin 3 := if 0 < χ then 2 else 0
    (∀ᵐ x ∂μ, TendstoLocallyUniformlyOn
      (fun r t => Real.log (arcAngleOsc T.toEquiv t
        (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) / Real.log r)
      (fun _ => 1 - c/a) (𝓝[>] 0) (Ioo c a)) →
    ∀ γ : M → ℝ → M, StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo T) γ (L i) →
      ∀ᵐ x ∂μ, ∀ v : M → W, (∀ y, ‖v y‖ = 1 ∧ Q.q y (v y) ∈ L 1 y) →
        (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < arcLengthOsc γ v x r) ∧
          Tendsto (fun r => Real.log (arcLengthOsc γ v x r) / Real.log r)
            (𝓝[>] 0) (𝓝 (1 - c/a)) := by
  by_cases hp : 0 < lineExponent 3 μ f (L 1)
  · simp only [ite_eq_left hp,abs_of_pos hp]
    exact length_of_gap Q f he hL hw.hs hw.hu hw.hsep hp hw.ha
  have hneg := lt_of_le_of_ne (le_of_not_gt hp) hn
  obtain ⟨hei,hiL,hs,hc,ha,hu,hsep,he₁,he₂⟩ :=
    ProjectiveModel.reverse_lines f he hL hw.hs hneg hw.ha_neg hw.hu_neg hw.hsep
  simp only [ite_eq_right hp,he₁,he₂]
  exact length_of_gap Q f.symm hei hiL hs hu hsep hc ha

end LedrappierYoung.StrongArc.SmoothFrame
