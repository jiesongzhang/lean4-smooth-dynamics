import TheoremBBridge.SlopeUnitMap
import TheoremBBridge.SlopeDisk

/-!
# Rate and recurrence inputs from the invariant lines

The center blocks are closed, nested and exhaust almost every point.
The fast and slow rates and their order only use the three invariant
lines. Absolute continuity is unnecessary for this part.
-/

open Set Filter MeasureTheory Manifold Bundle InvariantGraphs
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective
open InvariantGraphs.DOscillation SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc.LineFrame

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M W : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ChartedSpace V(3) M] [IsManifold I(3) ∞ M] [RiemannianBundle TX(3,M)]
    [IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure M} [IsProbabilityMeasure μ] {α : ℝ}
    {Q : SmoothFrame 3 M W} {f : C1PlusHolderDiffeo I(3) M α}
    {E : M → H ≃L[ℝ] W} {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    (P : LineFrame Q f E L)

include P in
theorem slow_lt :
    lineExponent 3 μ f (L 0) < lineExponent 3 μ f (L 1) := by
  simpa using (P.lines 0).exponent_lt_of_pow f (P.lines 1) 1 (μ := μ)
    (.of_forall fun x => by simpa only [pow_one] using P.slow x)

include P in
theorem realized (he : Ergodic f μ) :
    RatesRealized 3 μ f (fun i : Fin 3 => lineExponent 3 μ f (L i.rev)) := by
  intro i
  filter_upwards [(P.lines i.rev).ae_line_rate f he] with x hx
  obtain ⟨v,hv,hn⟩ := (P.lines i.rev).nontrivial x
  exact ⟨v,hn,hx v hv hn⟩

omit [MeasurableSpace M] [BorelSpace M] in
include P in
theorem uniform [Nonempty M] (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x) :
    ∃ τ > (0 : ℝ), ∀ x, Real.exp τ ≤ lineExpansion 3 f (L 2) x := by
  obtain ⟨g,hg,hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle V(3) TX(3,M) := ⟨g,hg.continuous,hg'⟩
  have hc := (P.lines 2).continuous_expansion f.holder.1
  obtain ⟨m,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  refine ⟨_, Real.log_pos (hu m), fun x => ?_⟩
  rw [Real.exp_log (one_pos.trans (hu m))]
  exact hm (mem_univ x)

variable [FiniteDimensional ℝ W]

theorem ae_past (he : Ergodic f μ) (i : Fin 3) :
    ∀ᵐ x ∂μ, HasRate
      (fun n => pastProduct f.toHomeomorph.toEquiv (fun y => |P.factor y i|) n x)
      (lineExponent 3 μ f (L i)) := by
  simp only [P.abs_factor]
  exact ae_pastProduct_rate f.toHomeomorph.toMeasurableEquiv he
    ((P.lines i).expansion_pos (T := f.toHomeomorph.toEquiv) f.holder.1 f.holder_symm.1)
    ((P.lines i).log_integrable f)

theorem ae_center_block (he : Ergodic f μ) (hc : 0 < lineExponent 3 μ f (L 1)) :
    ∀ᵐ x ∂μ, ∃ k : ℕ, x ∈ centerBlock f.toHomeomorph.toEquiv
      (fun y => |P.factor y 1|) (lineExponent 3 μ f (L 1)) k := by
  filter_upwards [P.ae_past he 1] with x hx
  refine mem_centerBlock_of_rate (fun z => ?_) hc hx
  rw [P.abs_factor]
  exact (P.lines 1).expansion_pos (T := f.toHomeomorph.toEquiv)
    f.holder.1 f.holder_symm.1 z

omit [BorelSpace M] [CompactSpace M] [IsProbabilityMeasure μ] in
theorem closed_center_block (k : ℕ) :
    IsClosed (centerBlock f.toHomeomorph.toEquiv
      (fun y => |P.factor y 1|) (lineExponent 3 μ f (L 1)) k) := by
  obtain ⟨g,hg,hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle V(3) TX(3,M) := ⟨g,hg.continuous,hg'⟩
  simp only [P.abs_factor]
  exact isClosed_centerBlock f.toHomeomorph ((P.lines 1).continuous_expansion f.holder.1) _ _

end LedrappierYoung.StrongArc.LineFrame
