import TheoremDLines

/-!
# Center graph estimates at the C² endpoint

The projectivized derivative needs only one derivative in this argument.
The angle limit, lower box bound and strict dimension gain do not
require a Hölder assumption on the second derivative of the base.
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


variable {U C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {α : ℝ} {T : N ≃ᵐ N} {angle : M → M → ℝ}

set_option maxHeartbeats 1700000 in
theorem ProjectiveBundle.endpoint_of_angle (P : ProjectiveBundle 5 3 proj J)
    (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U)
    (hT : ContMDiff I(5) I(5) 1 T) (hTi : ContMDiff I(5) I(5) 1 T.symm)
    (hp : ContMDiff I(5) I(3) 1 proj) (h : RayAction 3 T.toEquiv f.toHomeomorph.toEquiv J)
    (hcut : lineExponent 3 μ f U - lineExponent 3 μ f C < t) (hta : t < lineExponent 3 μ f U)
    (hang : ∀ x y, angle x y ≤ dist (graph (f := f.toHomeomorph.toEquiv) J hC x)
      (graph (f := f.toHomeomorph.toEquiv) J hC y))
    (hdiag : ∀ x, 0 ≤ angle x x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (angleOsc
      (fun x r => leafBall f.toHomeomorph.toEquiv t r x) angle x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - lineExponent 3 μ f C / lineExponent 3 μ f U))) :
    let φ := graph (f := f.toHomeomorph.toEquiv) J hC
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.graph_continuous (f := f.toHomeomorph.toEquiv) hC).measurable.aemeasurable).mpr inferInstance
    let a := lineExponent 3 μ f U
    let c := lineExponent 3 μ f C
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) := by
  obtain ⟨g,hg,hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(5) TX(5,N) := ⟨g,hg.continuous,hg'⟩
  have hac : lineExponent 3 μ f C < lineExponent 3 μ f U := by linarith
  obtain ⟨_, _, hb, _, hvert, _⟩ := P.center_volume f he hv hU hC hc hac hT hTi hp h
  have hfast := hb.center_cut f he hc ha (by linarith : lineExponent 3 μ f C < t) hta
  obtain ⟨gain, box⟩ := dimension_of_leaf_angle_limit f T.toEquiv μ he (by linarith) hta hfast hv
    hT hTi hp (P.graph_continuous (f := f.toHomeomorph.toEquiv) hC)
    (P.graph_semiconj hC f.holder.1 f.holder_symm.1 h)
    (P.graph_leftInverse (f := f.toHomeomorph.toEquiv) hC) hc hac hcut
    (hvert.mono fun _ hx => hx.growth) hang hdiag hlim
  norm_num only [Nat.cast_ofNat] at gain box
  exact ⟨gain, box⟩

open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc

namespace ProjectiveModel

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : SmoothFrame 3 M W} {A : M → H ≃L[ℝ] W}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

set_option maxHeartbeats 1800000 in
theorem endpoint_of_oscillation {Z : Type} [MetricSpace Z] {line : M → Z}
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (R : LineFrame Q (C1PlusHolderDiffeo.ofContMDiffTwo f) A L)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (ha : 2 * lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2))
    (hcut : lineExponent 3 μ f (L 2) - lineExponent 3 μ f (L 1) < t)
    (hta : t < lineExponent 3 μ f (L 2)) (D : AngleComparison A line)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toEquiv t line x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - lineExponent 3 μ f (L 1) / lineExponent 3 μ f (L 2)))) :
    let φ := graph (f := f.toEquiv) J (R.lines 1)
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) (R.lines 1)).measurable.aemeasurable).mpr
        inferInstance
    let a := lineExponent 3 μ f (L 2)
    let c := lineExponent 3 μ f (L 1)
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) := by
  obtain ⟨g,hg,hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(5) TX(5,N) := ⟨g,hg.continuous,hg'⟩
  have hac : lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2) := by linarith
  obtain ⟨b, hpos, hdist⟩ := P.centerChord_le R
  obtain ⟨angle, hang, hdiag, hl⟩ := D.scaled_limit hpos hdist
    (sub_pos.mpr ((div_lt_one (hc.trans hac)).mpr hac)) hlim
  exact P.bundle.endpoint_of_angle (T := (P.one.diffeo f).toHomeomorph.toMeasurableEquiv)
    (C1PlusHolderDiffeo.ofContMDiffTwo f) he hv (R.lines 2) (R.lines 1) hc ha
    (P.one.diffeo f).contMDiff (P.one.diffeo f).symm.contMDiff
    P.one.projection (P.one.diffeo_action f) hcut hta hang hdiag hl

variable [FiniteDimensional ℝ W] {arc : M → ℝ → M} {G : Set M}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 2200000 in
/-- Only the C² base and geometric data enter the rough alternative. -/
theorem endpoint_of_frame
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (R : LineFrame Q (C1PlusHolderDiffeo.ofContMDiffTwo f) A L)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (ha : 2 * lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2))
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (C : ArcParameter f.toEquiv arc) (h : UnitSpeed 3 C (L 2))
    (B : BackwardBlock f.toEquiv (lineExpansion 3 f (L 1)) G)
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2)) (hG : MeasurableSet G)
    (patch : CenterArc.Patch μ f.toEquiv arc (direction A) G Y) :
    let φ := graph (f := f.toEquiv) J (R.lines 1)
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) (R.lines 1)).measurable.aemeasurable).mpr
        inferInstance
    let a := lineExponent 3 μ f (L 2)
    let c := lineExponent 3 μ f (L 1)
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
      (∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
        (fun r => Real.log (arcOsc f.toEquiv t (direction A) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a))) := by
  let a := lineExponent 3 μ f (L 2)
  let c := lineExponent 3 μ f (L 1)
  have hfac : (fun y => |R.factor y 1|) = lineExpansion 3 f (L 1) :=
    funext fun y => R.abs_factor y 1
  have hbck : BackwardBlock f.toEquiv (fun y => |R.factor y 1|) G := hfac.symm ▸ B
  have hlim (t : ℝ) (ht : c < t) (hta : t < a) :
      ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toEquiv t (direction A) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a)) :=
    R.ae_direction he f.contMDiff hu hsep (hc.trans ht) ht hta C h hbck hc harc hG patch
  have ht : a-c < a-c/2 := by linarith only [show 0 < c from hc]
  have hta : a-c/2 < a := by linarith only [show 0 < c from hc]
  have hct : c < a-c/2 := by linarith only [ht, show 2*c < a from ha]
  obtain ⟨gain, box⟩ := P.endpoint_of_oscillation f he hv R hc ha ht hta
    (AngleComparison.canonical A) (hlim _ hct hta)
  exact ⟨gain, box, hlim⟩

set_option maxHeartbeats 2000000 in
theorem theoremD_endpoint (Q : SmoothFrame 3 M W)
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (ha : 2 * lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2))
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (C : ArcParameter f.toEquiv arc) (h : UnitSpeed 3 C (L 2))
    (B : BackwardBlock f.toEquiv (lineExpansion 3 f (L 1)) G)
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2)) (hG : MeasurableSet G)
    (patch : CenterArc.Patch μ f.toEquiv arc (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) G Y) :
    let φ := graph (f := f.toEquiv) J (hL 1)
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) (hL 1)).measurable.aemeasurable).mpr
        inferInstance
    let a := lineExponent 3 μ f (L 2)
    let c := lineExponent 3 μ f (L 1)
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
      (∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
        (fun r => Real.log (arcOsc f.toEquiv t (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a))) := by
  obtain ⟨E, ⟨R⟩⟩ := Q.exists_lineFrame (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
    (L := L) hL hs (fun x => (hu x).le) hsep
  rw [← R.direction_eq] at patch ⊢
  exact P.endpoint_of_frame f he hv R hc ha hu hsep C h B harc hG patch

end ProjectiveModel
end
end LedrappierYoung.Vertical
