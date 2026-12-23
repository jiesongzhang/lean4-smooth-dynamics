import RenormalisationCLT.Pesin.Charts.AtlasBounds

/-!
# Derivative estimates on pairs of compact collars

Use the same pair of ordinary charts in reverse order for the inverse
dynamics. Their derivatives compose to the identity, giving a uniform
lower bound as well as the forward norm and Hölder bounds.
-/

open Set Metric Filter Manifold Bundle MeasureTheory
open scoped Manifold ContDiff Topology
open RenormalisationCLT.PesinUnstable.Charts

namespace RenormalisationCLT.Pesin.CollaredTangentAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {α : ℝ}

private theorem chartRep_inverse (f : C1PlusHolderDiffeo I M α) {x a b : M}
    (hx : x ∈ (extChartAt I a).source) (hf : f x ∈ (extChartAt I b).source) (v : E) :
    fderiv ℝ (chartRep I f.toHomeomorph.symm b a) (extChartAt I b (f x))
      (fderiv ℝ (chartRep I f a b) (extChartAt I a x) v) = v := by
  let e := extChartAt I a
  let h := extChartAt I b
  let g := chartRep I f a b
  let j := chartRep I f.toHomeomorph.symm b a
  have hx' : e x ∈ chartDom I f a b := by
    refine ⟨e.map_source hx, ?_⟩
    change f (e.symm (e x)) ∈ h.source
    rwa [e.left_inv hx]
  have hy' : h (f x) ∈ chartDom I f.toHomeomorph.symm b a := by
    refine ⟨h.map_source hf, ?_⟩
    change f.toHomeomorph.symm (h.symm (h (f.toHomeomorph x))) ∈ e.source
    rwa [h.left_inv (show f.toHomeomorph x ∈ h.source from hf), Homeomorph.symm_apply_apply]
  have heq : g (e x) = h (f x) := by
    change h (f (e.symm (e x))) = _
    rw [e.left_inv hx]
  have hn := (isOpen_chartDom f.toHomeomorph.continuous a b).mem_nhds hx'
  have hcomp : j ∘ g =ᶠ[𝓝 (e x)] id := by
    filter_upwards [hn] with p hp
    change e (f.toHomeomorph.symm (h.symm (h (f.toHomeomorph (e.symm p))))) = p
    rw [h.left_inv hp.2, Homeomorph.symm_apply_apply, e.right_inv hp.1]
  have hdg : DifferentiableAt ℝ g (e x) :=
    ((contDiffOn_chartRep f.holder.1 a b).contDiffAt hn).differentiableAt one_ne_zero
  have hdj : DifferentiableAt ℝ j (g (e x)) := by
    rw [heq]
    exact ((contDiffOn_chartRep f.holder_symm.1 b a).contDiffAt
      ((isOpen_chartDom f.toHomeomorph.symm.continuous b a).mem_nhds hy')).differentiableAt one_ne_zero
  have hc := hcomp.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (e x) hdj hdg, fderiv_id, heq] at hc
  exact DFunLike.congr_fun hc v

variable [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] {μ : Measure M} (C : CollaredTangentAtlas I μ)

private theorem exists_collar_upper {g : M → M} (hg : ContMDiff I I 1 g) :
    ∃ B : ℝ, ∀ (i j : Fin C.N) (x : M), x ∈ closedBall (C.centre i) (C.outer i) →
      g x ∈ closedBall (C.centre j) (C.outer j) →
      ‖fderiv ℝ (chartRep I g (C.centre i) (C.centre j)) (extChartAt I (C.centre i) x)‖ ≤ B := by
  have hone (i j : Fin C.N) : ∃ B : ℝ, ∀ x ∈ closedBall (C.centre i) (C.outer i),
      g x ∈ closedBall (C.centre j) (C.outer j) →
      ‖fderiv ℝ (chartRep I g (C.centre i) (C.centre j)) (extChartAt I (C.centre i) x)‖ ≤ B := by
    let A := closedBall (C.centre i) (C.outer i) ∩ g ⁻¹' closedBall (C.centre j) (C.outer j)
    let e := extChartAt I (C.centre i)
    have hc : IsCompact A :=
      (isClosed_closedBall.inter (isClosed_closedBall.preimage hg.continuous)).isCompact
    have hs : A ⊆ e.source := fun _ hx => C.closedBall_subset_source i hx.1
    have hi := hc.image_of_continuousOn ((continuousOn_extChartAt _).mono hs)
    have hsub : e '' A ⊆ chartDom I g (C.centre i) (C.centre j) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨e.map_source (hs hx), ?_⟩
      change g (e.symm (e x)) ∈ (extChartAt I (C.centre j)).source
      rw [e.left_inv (hs hx)]
      exact C.closedBall_subset_source j hx.2
    obtain ⟨B, hB⟩ := hi.exists_bound_of_continuousOn
      (((contDiffOn_chartRep hg _ _).continuousOn_fderiv_of_isOpen
        (isOpen_chartDom hg.continuous _ _) le_rfl).mono hsub)
    exact ⟨B, fun x hx hfx => hB _ (mem_image_of_mem e (show x ∈ A from ⟨hx, hfx⟩))⟩
  choose B hB using hone
  obtain ⟨L, hL⟩ := (finite_range (fun p : Fin C.N × Fin C.N => B p.1 p.2)).bddAbove
  exact ⟨L, fun i j x hx hfx => (hB i j x hx hfx).trans (hL (mem_range_self (i,j)))⟩

/-- All chart pairs share the same norm and conorm bounds on the part
of the input collar mapping to the output collar. -/
theorem exists_collar_derivative_bounds (f : C1PlusHolderDiffeo I M α) :
    ∃ B ≥ (1 : ℝ), ∀ (i j : Fin C.N) (x : M), x ∈ closedBall (C.centre i) (C.outer i) →
      f x ∈ closedBall (C.centre j) (C.outer j) →
      let J := fderiv ℝ (chartRep I f (C.centre i) (C.centre j)) (extChartAt I (C.centre i) x)
      ‖J‖ ≤ B ∧ ∀ v, ‖v‖ ≤ B * ‖J v‖ := by
  obtain ⟨A, hA⟩ := C.exists_collar_upper f.holder.1
  obtain ⟨L, hL⟩ := C.exists_collar_upper f.holder_symm.1
  refine ⟨max 1 (max A L), le_max_left _ _, fun i j x hx hf =>
    ⟨(hA i j x hx hf).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩⟩
  intro v
  have hback := hL j i (f x) hf (by
    change f.toHomeomorph.symm (f.toHomeomorph x) ∈ _
    rwa [Homeomorph.symm_apply_apply])
  have heq := chartRep_inverse f (C.closedBall_subset_source i hx) (C.closedBall_subset_source j hf) v
  exact (congrArg norm heq.symm).le.trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hback.trans ((le_max_right _ _).trans (le_max_right _ _)))
      (norm_nonneg _)))

/-- The same Hölder constant works on every pair of compact collars. -/
theorem exists_collar_derivative_holder [FiniteDimensional ℝ E] (f : C1PlusHolderDiffeo I M α) :
    ∃ B ≥ (0 : ℝ), ∀ (i j : Fin C.N) (x : M), x ∈ closedBall (C.centre i) (C.outer i) →
      f x ∈ closedBall (C.centre j) (C.outer j) →
      ∀ y ∈ closedBall (C.centre i) (C.outer i), f y ∈ closedBall (C.centre j) (C.outer j) →
      let e := extChartAt I (C.centre i)
      let g := chartRep I f (C.centre i) (C.centre j)
      ‖fderiv ℝ g (e x) - fderiv ℝ g (e y)‖ ≤ B * dist (e x) (e y) ^ α := by
  choose r hr A _ hU using fun i j => C.exists_chartRep_bounds f.holder f.β_pos f.β_le_one i j
  obtain ⟨B, hB⟩ := (finite_range (fun p : Fin C.N × Fin C.N => A p.1 p.2)).bddAbove
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro i j x hx hfx y hy hfy e g
  let W := closedBall (C.centre i) (C.outer i) ∩
    f ⁻¹' closedBall (C.centre j) (C.outer j)
  have hmem (z : M) (hz : z ∈ W) : e z ∈ cthickening (r i j) (e '' W) :=
    closedBall_subset_cthickening (mem_image_of_mem e hz) _ (mem_closedBall_self (hr i j).le)
  rw [dist_eq_norm]
  refine ((hU i j).2.2 _ (hmem x ⟨hx, hfx⟩) _ (hmem y ⟨hy, hfy⟩)).trans ?_
  exact mul_le_mul_of_nonneg_right ((hB (mem_range_self (i,j))).trans (le_max_right _ _))
    (Real.rpow_nonneg (norm_nonneg _) _)

end RenormalisationCLT.Pesin.CollaredTangentAtlas
