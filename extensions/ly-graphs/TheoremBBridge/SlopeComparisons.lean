import TheoremBBridge.SlopeRates

/-!
# The two strong-arc comparisons on an ergodic base

All constants except the intrinsic coverage radius can be fixed
before choosing the origin x. The threshold t is free to range over
the whole positive gap above the center.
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

variable [FiniteDimensional ℝ W] [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    {arc : M → ℝ → M} {Z : Type} [MetricSpace Z] {line : M → Z} {t : ℝ} {G : Set M}

set_option maxHeartbeats 900000 in
theorem ae_comparisons (he : Ergodic f μ) (hf : ContMDiff I(3) I(3) 2 f)
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (ht : 0 < t) (hct : lineExponent 3 μ f (L 1) < t) (hta : t < lineExponent 3 μ f (L 2))
    (C : ArcParameter f.toHomeomorph.toEquiv arc) (h : UnitSpeed 3 C (L 2))
    (D : AngleComparison E line) (hl : Continuous line)
    (B : BackwardBlock f.toHomeomorph.toEquiv (fun y => |P.factor y 1|) G) :
    ∃ params : SlopeConstants, ∃ R > (0 : ℝ), ∀ᵐ x ∂μ,
      SlopeComparisons f.toHomeomorph.toEquiv t line arc G params R x
        (growth (fun i => Q.action f (f^[i] x)) (fun i => E (f^[i] x)) 2)
        (growth (fun i => Q.action f (f^[i] x)) (fun i => E (f^[i] x)) 1) := by
  obtain ⟨τ,hτ,hτ'⟩ := P.uniform hu
  obtain ⟨A,_,hA⟩ := P.exists_arcMap hf C h hτ hτ' hsep
  let lam := fun i : Fin 3 => lineExponent 3 μ f (L i.rev)
  have hs : lineExponent 3 μ f (L 0) < lineExponent 3 μ f (L 1) := P.slow_lt
  have hdec : StrictAnti lam := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i
    · exact hct.trans hta
    · exact hs
  have hg : ∀ i, t ≤ lam i → i = 0 := by
    intro i hi
    fin_cases i
    · rfl
    · exact (hct.not_ge hi).elim
    · exact ((hs.trans hct).not_ge hi).elim
  let F := P.motion hf
  let J := F.chart D (CompactSpace.uniformContinuous_of_continuous hl)
  have hd (y : M) := And.intro (h.smooth y 0 (by simpa using C.hr.le))
    (h.speed y 0 (by simpa using C.hr.le))
  have hcov := A.ae_covers_at Q.q he F.fast hd hA (P.realized he) hdec 0 ht hta hg
    (P.ae_past he 2)
  refine ⟨J.params (A.trackingBounds B), A.radius J, A.radius_pos J, ?_⟩
  filter_upwards [hcov, P.ae_past he 2] with x hx hx'
  have hprod := F.products (x := x) (F.frame x) (fun _ => rfl) (fun _ => rfl)
  exact A.comparisons_at B J hprod ht hta hx' hx (A.radius_pos J) le_rfl

end LedrappierYoung.StrongArc.LineFrame
