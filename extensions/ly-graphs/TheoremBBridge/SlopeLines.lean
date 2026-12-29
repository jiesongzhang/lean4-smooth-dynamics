import TheoremBBridge.SlopeDerivative

/-!
# Signed factors from the three invariant tangent lines

The sign in each step comes from the chosen two endpoint generators.
The absolute factors agree with the intrinsic derivative expansions.
Pointwise strict domination of the slow line gives a uniform ratio
by compactness and continuity of the line expansions.
-/

open Set Manifold Bundle InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

noncomputable section

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M W : Type} [MetricSpace M] [ChartedSpace V(3) M]
    [IsManifold I(3) ∞ M] [RiemannianBundle TX(3,M)]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {α : ℝ}

/-- The directions are ordered slow, center and fast. No orientation
of the invariant lines is required. -/
structure LineFrame (Q : SmoothFrame 3 M W) (f : C1PlusHolderDiffeo I(3) M α)
    (E : M → H ≃L[ℝ] W) (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    extends Axes E where
  lines : ∀ i, InvariantTangentLine 3 f (L i)
  aligned : ∀ x i, Q.q x (E x (axis i)) ∈ L i x
  slow : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x
  fast : ∀ x, 1 ≤ lineExpansion 3 f (L 2) x
  dominated : ∀ x, lineExpansion 3 f (L 1) x ≤ lineExpansion 3 f (L 2) x

namespace LineFrame

variable {Q : SmoothFrame 3 M W} {f : C1PlusHolderDiffeo I(3) M α}
    {E : M → H ≃L[ℝ] W} {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    (P : LineFrame Q f E L)

include P in
theorem unit_column (x : M) (i : Fin 3) : ‖Q.q x (E x (axis i))‖ = 1 :=
  ((Q.q x).norm_map _).trans (P.unit x i)

variable [FiniteDimensional ℝ W]

include P in
theorem exists_factor (x : M) (i : Fin 3) :
    ∃ a : ℝ, Q.action f x (E x (axis i)) = a • E (f x) (axis i) := by
  have hv := (P.lines i).invariant x _ (P.aligned x i)
  have hn : Q.q (f x) (E (f x) (axis i)) ≠ 0 :=
    norm_ne_zero_iff.mp ((P.unit_column _ _).trans_ne one_ne_zero)
  rw [(P.lines i).span (P.aligned _ _) hn] at hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
  refine ⟨a, (Q.q (f x)).injective ?_⟩
  rw [Q.action_apply, map_smul, ha]

def factor (x : M) (i : Fin 3) : ℝ := (P.exists_factor x i).choose

theorem step (x : M) (i : Fin 3) :
    Q.action f x (E x (axis i)) = P.factor x i • E (f x) (axis i) :=
  (P.exists_factor x i).choose_spec

theorem abs_factor (x : M) (i : Fin 3) : |P.factor x i| = lineExpansion 3 f (L i) x := by
  have h := (P.lines i).norm_eq x (P.aligned x i)
  rw [← Q.action_apply, P.step, map_smul, norm_smul, Real.norm_eq_abs, P.unit_column,
    P.unit_column, mul_one, mul_one] at h
  exact h

variable [CompactSpace M] [IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)]
    [Nonempty M] [IsRiemannianManifold I(3) M]

/-- The C² hypothesis is only used for the Lipschitz bound on the
trivialized derivative, not for any chosen line or moving frame. -/
def motion (hf : ContMDiff I(3) I(3) 2 f) :
    Motion f.toHomeomorph.toEquiv (Q.action f) E P.factor := by
  classical
  let y : M := Classical.arbitrary M
  let hLip := Q.exists_lipschitz f hf (E y)
  let : IsContinuousRiemannianBundle V(3) TX(3,M) := by
    obtain ⟨g, hg, hg'⟩ := (inferInstance :
      IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)).exists_contMDiff
    exact ⟨g, hg.continuous, hg'⟩
  have hc := (P.lines 1).continuous_expansion f.holder.1
  have hp := (P.lines 1).expansion_pos (T := f.toHomeomorph.toEquiv)
    f.holder.1 f.holder_symm.1
  have hratio : Continuous (fun z => lineExpansion 3 f (L 0) z / lineExpansion 3 f (L 1) z) :=
    ((P.lines 0).continuous_expansion f.holder.1).div hc (fun z => (hp z).ne')
  let m := (isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn).choose
  let p := (isCompact_univ.exists_isMaxOn univ_nonempty hratio.continuousOn).choose
  have hm := (isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn).choose_spec.2
  have hθ := (isCompact_univ.exists_isMaxOn univ_nonempty hratio.continuousOn).choose_spec.2
  refine ⟨P.toAxes, P.step, hLip.choose, hLip.choose_spec.1, hLip.choose_spec.2,
    lineExpansion 3 f (L 1) m, hp _, fun x => ?_,
    lineExpansion 3 f (L 0) p / lineExpansion 3 f (L 1) p, ?_, ?_, fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · rw [P.abs_factor]
    exact hm (mem_univ x)
  · exact div_nonneg ((P.lines 0).expansion_pos (T := f.toHomeomorph.toEquiv)
      f.holder.1 f.holder_symm.1 p).le (hp p).le
  · exact (div_lt_one (hp p)).mpr (P.slow p)
  · rw [abs_div, P.abs_factor, P.abs_factor]
    exact hθ (mem_univ x)
  · rw [P.abs_factor]
    exact P.fast x
  · rw [P.abs_factor, P.abs_factor]
    exact P.dominated x

end LineFrame

end

end LedrappierYoung.StrongArc
