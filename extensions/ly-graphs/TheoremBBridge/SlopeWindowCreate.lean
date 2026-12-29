import TheoremBBridge.SlopeWindowOrder
import TheoremBBridge.SlopeWindowFixed

/-!
# Invariant tangent lines constructed from uniform derivative control

The charts use a signed eigenbasis, without choosing in advance any
invariant distribution or assuming full support of the probability.
-/

open MeasureTheory Manifold Bundle Filter Set
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

namespace SmoothFrame

variable (Q : SmoothFrame 3 M W) {α : ℝ}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
open Cone LedrappierYoung.Vertical

variable (b : Coeff ≃L[ℝ] W) {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {r : Fin 3 → ℝ} {δ γ : ℝ}

set_option maxHeartbeats 1100000

omit [FiniteDimensional ℝ W] in
theorem section_cont (p : M → Coeff) (hp : Continuous p) :
    Continuous (fun x => (⟨x,Q.q x (b (p x))⟩ : TangentBundle I(3) M)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (FiberBundle.continuousAt_section E(3) (s := fun y => Q.q y (b (p y))) x).mpr
  let e := trivializationAt E(3) TX(3,M) x
  have ht (i : Fin 3) : ContinuousAt (fun y => (e ⟨y,Q.q y (column b i)⟩).2) x :=
    (FiberBundle.continuousAt_section E(3) (s := fun y => Q.q y (column b i)) x).mp
      (Q.section_smooth (column b i)).continuous.continuousAt
  have hu (i : Fin 3) : ContinuousAt (fun y => p y i • (e ⟨y,Q.q y (column b i)⟩).2) x :=
    ((continuous_apply i).comp hp).continuousAt.smul (ht i)
  have hsum : ContinuousAt (fun y => ∑ i, p y i • (e ⟨y,Q.q y (column b i)⟩).2) x := by
    simp only [Fin.sum_univ_three]
    exact ((hu 0).add (hu 1)).add (hu 2)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
  have hw : b (p y) = ∑ i, p y i • column b i := by
    conv_lhs => rw [pi_eq_sum_univ' (p y)]
    simp only [map_sum,map_smul,column]
  symm
  change (∑ i, p y i • (e ⟨y,Q.q y (column b i)⟩).2) = (e ⟨y,Q.q y (b (p y))⟩).2
  simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hy,hw,map_sum,map_smul]

theorem continuous_inBasis (f : C1PlusHolderDiffeo I(3) M α) (p : M → Coeff)
    (hp : Continuous p) : Continuous fun x => Q.inBasis b f x (p x) :=
  b.symm.continuous.comp (Q.inverse_smooth.continuous.comp
    ((f.holder.1.continuous_tangentMap le_rfl).comp (Q.section_cont b p hp)))

theorem invariant_span {j : Fin 3} {p : M → Coeff}
    (P : Cone.Line f.toHomeomorph.toEquiv (Q.inBasis b f) j p) :
    InvariantTangentLine 3 f (fun x => ℝ ∙ Q.q x (b (p x))) := by
  refine InvariantTangentLine.of_section (Q.section_cont b p P.cont) (fun x => ?_) ?_
  · exact (Q.q x).map_ne_zero_iff.mpr
      (b.map_ne_zero_iff.mpr (norm_ne_zero_iff.mp ((P.norm x).trans_ne one_ne_zero)))
  intro x
  refine ⟨Q.inBasis b f x (p x) j,?_⟩
  conv_lhs => rw [← Q.action_apply,← Q.inBasis_apply b,P.eq,map_smul,map_smul]
  rfl

variable [CompactSpace M]

theorem create_lines (H : Narrow (Q.inBasis b f) r δ γ)
    (hu : ∀ i, ‖column b i‖ = 1) :
    ∃ (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
      (hL : ∀ i, InvariantTangentLine 3 f (L i)),
      ∀ i x, dist (Q.observation (hL i) x) (antipodes (column b i)) ≤
        2 * (‖b.toContinuousLinearMap‖ * (2 * δ / γ)) := by
  choose p P using H.exists_line (f := f.toHomeomorph.toEquiv)
    f.holder.1.continuous f.holder_symm.1.continuous (Q.continuous_inBasis b f)
  refine ⟨fun i x => ℝ ∙ Q.q x (b (p i x)), fun i => Q.invariant_span b (P i),?_⟩
  intro i x
  exact Q.near_column b H (hu i) (Q.invariant_span b (P i)) (P i)
    (fun _ => Submodule.mem_span_singleton_self _) x

/-- Every sufficiently close derivative has all three continuous invariant
directions. The tolerance is uniform in the diffeomorphism. -/
theorem perturbed_lines (A : W →L[ℝ] W)
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (f : C1PlusHolderDiffeo I(3) M α),
      (∀ x, ‖(Q.action f x).toContinuousLinearMap - A‖ < ε) →
      ∃ (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        ∀ i x, dist (Q.observation (hL i) x) (antipodes (column b i)) < η := by
  obtain ⟨ε,hε,h⟩ := tolerance (X := M) b A hA hs hc hf hη
  refine ⟨ε,hε,?_⟩
  intro f hD
  obtain ⟨δ,γ,H,hlt⟩ := h (fun x => (Q.action f x).toContinuousLinearMap) hD
  obtain ⟨L,hL,hE⟩ := Q.create_lines b (f := f) H hu
  exact ⟨L,hL,fun i x => (hE i x).trans_lt hlt⟩

open scoped Manifold
variable [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]

/-- The same three lines are valid for every probability, with both
forward and backward rate inequalities and a prescribed angular tolerance. -/
theorem exists_split
    (A : W →L[ℝ] W) (r : Fin 3 → ℝ)
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      ∃ (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        (∀ i x, dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL i) x)
          (antipodes (column b i)) < η) ∧
        ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L := by
  obtain ⟨ρ,hρ,h⟩ := Q.exists_window_of_eigenlines A (column b) r hu hA hs hc hf
  obtain ⟨ε,hε,hl⟩ := Q.perturbed_lines (α := 1) b A hA hu hs hc hf (lt_min hη hρ)
  refine ⟨min ε ρ,lt_min hε hρ,?_⟩
  intro f hD
  obtain ⟨L,hL,hE⟩ := hl (C1PlusHolderDiffeo.ofContMDiffTwo f)
    (fun x => (lt_min_iff.mp (hD x)).1)
  exact ⟨L,hL,fun i x => (lt_min_iff.mp (hE i x)).1,
    h f hL (fun x => (lt_min_iff.mp (hD x)).2) (fun i x => (lt_min_iff.mp (hE i x)).2)⟩

end SmoothFrame
end LedrappierYoung.StrongArc
