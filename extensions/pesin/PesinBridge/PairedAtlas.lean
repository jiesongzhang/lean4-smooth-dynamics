import PesinBridge.PairCoordinates
import PesinBridge.CollarDerivative

/-!
# Uniform derivative control in paired coordinates

For nearby points both the initial and the image charts agree. The
ordinary Hölder estimates therefore apply in a common pair of charts.
Outside that radius the uniform operator norm suffices.
-/

open Set Metric MeasureTheory Bundle Manifold Filter Topology
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado
open RenormalisationCLT.PesinUnstable.Charts

namespace InvariantGraphs.PairAtlas

local notation "I(" d ")" => 𝓘(ℝ, Eu d)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Eu k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I(k) x)]
    [MeasurableSpace M] {μ : Measure M} {α : ℝ}
    {C : CollaredTangentAtlas I(k) μ} (A : PairAtlas C)

/-- Chain rule for a parametrization read in the charts fixed by the point pair. -/
theorem J_comp (f : C1PlusHolderDiffeo I(k) M α) (x : M) {d : ℕ} {P : Eu d → M}
    (hp : ContMDiff I(d) I(k) 1 P) (u : Eu d) :
    fderiv ℝ ((extChartAt I(k) (A.c (f x) (f (P u)))) ∘ (f ∘ P)) u =
      (A.J f x (P u)).comp (fderiv ℝ ((extChartAt I(k) (A.c x (P u))) ∘ P) u) := by
  let a := A.c x (P u)
  let b := A.c (f x) (f (P u))
  let e := extChartAt I(k) a
  let h := extChartAt I(k) b
  let g := chartRep I(k) f a b
  have hs : P u ∈ e.source := A.source x (P u)
  have hs' : P u ∈ (chartAt (Eu k) a).source := by rwa [← extChartAt_source (I := I(k))]
  have hh : f (P u) ∈ h.source := A.source (f x) (f (P u))
  have hdom : e (P u) ∈ chartDom I(k) f a b := by
    refine ⟨e.map_source hs, ?_⟩
    change f (e.symm (e (P u))) ∈ h.source
    rwa [e.left_inv hs]
  have hd : DifferentiableAt ℝ g ((e ∘ P) u) :=
    ((contDiffOn_chartRep f.holder.1 a b).contDiffAt
      ((isOpen_chartDom f.toHomeomorph.continuous a b).mem_nhds hdom)).differentiableAt one_ne_zero
  have he : ContMDiffAt I(k) I(k) 1 e (P u) :=
    contMDiffOn_extChartAt.contMDiffAt ((chartAt (Eu k) a).open_source.mem_nhds hs')
  have hdp : DifferentiableAt ℝ (e ∘ P) u :=
    (contMDiffAt_iff_contDiffAt.mp (he.comp u (hp u))).differentiableAt one_ne_zero
  have heq : h ∘ (f ∘ P) =ᶠ[𝓝 u] g ∘ (e ∘ P) := by
    filter_upwards [hp.continuous.continuousAt
      ((isOpen_extChartAt_source a).mem_nhds hs)] with v hv
    change h (f (P v)) = h (f (e.symm (e (P v))))
    rw [e.left_inv hv]
  exact heq.fderiv_eq.trans (fderiv_comp u hd hdp)

/-- One constant bounds the norm, inverse norm and difference from the
reference derivative for every pair of points in the manifold. -/
theorem exists_J_bound [CompactSpace M] (f : C1PlusHolderDiffeo I(k) M α) :
    ∃ B ≥ (1 : ℝ), ∀ x y, ‖A.J f x y‖ ≤ B ∧ (∀ v, ‖v‖ ≤ B * ‖A.J f x y v‖) ∧
      ‖A.J f x x - A.J f x y‖ ≤ B * dist x y ^ α := by
  obtain ⟨K, hK, hder⟩ := C.exists_collar_derivative_bounds f
  obtain ⟨H, hH, hholder⟩ := C.exists_collar_derivative_holder f
  have hnorm (x y : M) : ‖A.J f x y‖ ≤ K ∧ ∀ v, ‖v‖ ≤ K * ‖A.J f x y v‖ :=
    hder (A.idx x y) (A.idx (f x) (f y)) y (A.mem x y) (A.mem (f x) (f y))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.holder.1.continuous) A.r A.pos
  let d := min A.r δ
  have hd : 0 < d := lt_min A.pos hδ
  let B := max K (max (H * A.L ^ α) ((K + K) / d ^ α))
  have hKB : K ≤ B := le_max_left _ _
  have hB : 1 ≤ B := hK.trans hKB
  refine ⟨B, hB, fun x y => ⟨(hnorm x y).1.trans hKB, fun v =>
    ((hnorm x y).2 v).trans (mul_le_mul_of_nonneg_right hKB (norm_nonneg _)), ?_⟩⟩
  by_cases hxy : dist x y < d
  · obtain ⟨hs, ht⟩ := lt_min_iff.mp hxy
    have hi := A.same x y hs
    have hj := A.same (f x) (f y) (hsmall ht)
    have hy := A.mem x y
    have hfy := A.mem (f x) (f y)
    rw [hi] at hy
    rw [hj] at hfy
    have hh := hholder _ _ _ (A.mem x x) (A.mem (f x) (f x)) y hy hfy
    unfold J c
    rw [hi, hj]
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (A.bound x y hs) f.β_pos.le) hH).trans ?_)
    rw [Real.mul_rpow A.lip dist_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg dist_nonneg _)
  · have hbound : K + K ≤ B * d ^ α :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hd α)).mp
        ((le_max_right _ _).trans (le_max_right _ _))
    exact (norm_sub_le _ _).trans ((add_le_add (hnorm x x).1 (hnorm x y).1).trans
      (hbound.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hd.le (not_lt.mp hxy) f.β_pos.le) (zero_le_one.trans hB))))

end InvariantGraphs.PairAtlas
