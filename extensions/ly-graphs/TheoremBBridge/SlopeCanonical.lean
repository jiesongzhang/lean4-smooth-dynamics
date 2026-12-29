import TheoremBBridge.SlopeDirection
import TheoremBBridge.SlopeScale

/-!
# Continuity and oscillation of the unoriented center

Local generators suffice for continuity of the two-point observation.
Their signs are irrelevant both here and in the slope comparison.
-/

open Set Filter MeasureTheory Manifold Bundle InvariantGraphs
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open InvariantGraphs.DOscillation RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc.LineFrame

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M W : Type} [MetricSpace M] [ChartedSpace V(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α : ℝ} {Q : SmoothFrame 3 M W} {f : C1PlusHolderDiffeo I(3) M α}
    {E : M → H ≃L[ℝ] W} {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    (P : LineFrame Q f E L)

include P in
theorem direction_of_generator (x : M) (i : Fin 3) (v : TangentSpace I(3) x)
    (hv : v ∈ L i x) (hn : v ≠ 0) :
    antipodes (‖(Q.q x).symm v‖⁻¹ • (Q.q x).symm v) = antipodes (E x (axis i)) := by
  have he : Q.q x (E x (axis i)) ≠ 0 :=
    norm_ne_zero_iff.mp ((P.unit_column x i).trans_ne one_ne_zero)
  rw [(P.lines i).span (P.aligned x i) he] at hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have ha : a ≠ 0 := fun hz => hn (by rw [hz, zero_smul])
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply, norm_smul, P.unit, mul_one,
      Real.norm_eq_abs, smul_smul]
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, inv_mul_cancel₀ ha, one_smul]
  · rw [abs_of_nonpos h, inv_neg, neg_mul, inv_mul_cancel₀ ha, neg_one_smul, antipodes_neg]

set_option maxHeartbeats 800000 in
include P in
theorem continuous_column (i : Fin 3) :
    Continuous (fun x => antipodes (E x (axis i))) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨v, hv, hs⟩ := (P.lines i).local_span x
  let w : M → W := fun y => (Q.q y).symm (v y)
  have hw : ContinuousAt w x := by
    exact Q.inverse_smooth.continuous.continuousAt.comp
      (f := fun y => (⟨y, v y⟩ : TangentBundle I(3) M)) hv
  have hn : ‖w x‖ ≠ 0 := norm_ne_zero_iff.mpr
    ((map_ne_zero_iff _ (Q.q x).symm.injective).mpr hs.self_of_nhds.1)
  have hu := (hw.norm.inv₀ hn).smul hw
  apply (continuous_antipodes.continuousAt.comp hu).congr_of_eventuallyEq
  filter_upwards [hs] with y hy
  refine (P.direction_of_generator y i (v y) ?_ hy.1).symm
  rw [hy.2]
  exact Submodule.mem_span_singleton_self _

include P in
theorem continuous_direction : Continuous (direction E) := P.continuous_column 1

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)]
    {μ : Measure M} [IsProbabilityMeasure μ] [FiniteDimensional ℝ W] [ConnectedSpace M]
    [IsRiemannianManifold I(3) M] {arc : M → ℝ → M} {t : ℝ} {G : Set M}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem ae_direction (he : Ergodic f μ) (hf : ContMDiff I(3) I(3) 2 f)
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (ht : 0 < t) (hct : lineExponent 3 μ f (L 1) < t) (hta : t < lineExponent 3 μ f (L 2))
    (C : ArcParameter f.toHomeomorph.toEquiv arc) (h : UnitSpeed 3 C (L 2))
    (B : BackwardBlock f.toHomeomorph.toEquiv (fun y => |P.factor y 1|) G)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2)) (hG : MeasurableSet G)
    (patch : CenterArc.Patch μ f.toHomeomorph.toEquiv arc (direction E) G Y) :
    ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toHomeomorph.toEquiv t (direction E) x r) /
      Real.log r) (𝓝[>] 0) (𝓝 (1 - lineExponent 3 μ f (L 1) / lineExponent 3 μ f (L 2))) :=
  P.ae_oscillation he hf hu hsep ht hct hta C h (AngleComparison.canonical E)
    P.continuous_direction B hc harc hG patch

end LedrappierYoung.StrongArc.LineFrame
