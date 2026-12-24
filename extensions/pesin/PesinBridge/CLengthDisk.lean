import PesinBridge.CLengthPair

/-!
# Lipschitz paths through a fast disk

Take segments in the immersed coordinates at the starting center.
Pairwise contraction of one fixed tube makes all of their inverse
images short in the intrinsic distance of the target leaf. The same
radius and the same starting time work for every point of the disk.
-/

open Set Metric Bundle MeasureTheory Filter Topology
open scoped ContDiff Manifold NNReal
open RenormalisationCLT.Pesin
open SmoothDynamics.Pesin

namespace InvariantGraphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {F : M ≃ M} {x : M} {β t R : ℝ} {L : ImmersedLeaf I M β}

omit [FiniteDimensional ℝ E] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [BorelSpace M] in
theorem immersedLeaf_param_lip {μ : Measure M} (C : CollaredTangentAtlas I μ)
    (L : ImmersedLeaf I M β) (w : EuclideanSpace ℝ (Fin L.dim)) :
    ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ u ∈ ball w r, ∀ v ∈ ball w r,
      dist (L.param u) (L.param v) ≤ B * dist u v := by
  let x := L.param w
  let i := C.pick x
  let e := extChartAt I (C.centre i)
  have hx : L.param w ∈ e.source := C.mem_chart_source x
  have he : ContMDiffAt I 𝓘(ℝ,E) 1 e (L.param w) :=
    contMDiffOn_extChartAt.contMDiffAt (by rw [← extChartAt_source (I := I)]; exact (isOpen_extChartAt_source _).mem_nhds hx)
  have h := contMDiffAt_iff_contDiffAt.mp (he.comp w (L.holder.1 w))
  obtain ⟨K,U,hU,hK⟩ := h.exists_lipschitzOnWith
  obtain ⟨d,hd,hinv⟩ := C.exists_inverseBounds i (C.inner_lt_outer i) le_rfl
  obtain ⟨_,_,hi⟩ := hinv x (ball_subset_closedBall (C.pick_mem x))
  have hsrc : L.param ⁻¹' e.source ∈ 𝓝 w :=
    (L.holder.1 w).continuousAt ((isOpen_extChartAt_source _).mem_nhds hx)
  have hb : (e ∘ L.param) ⁻¹' ball (e x) d ∈ 𝓝 w := h.continuousAt (ball_mem_nhds _ hd)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (inter_mem hsrc hb))
  refine ⟨r,hr,C.coordinates.bound * K,mul_nonneg C.coordinates.bound_pos.le K.coe_nonneg,?_⟩
  intro u hu v hv
  have hh := hi _ (hs hu).2.2 _ (hs hv).2.2
  change dist (e.symm (e (L.param u))) (e.symm (e (L.param v))) ≤ _ at hh
  rw [e.left_inv (hs hu).2.1, e.left_inv (hs hv).2.1] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (hK.dist_le_mul _ (hs hu).1 _ (hs hv).1) C.coordinates.bound_pos.le)

omit [FiniteDimensional ℝ E] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [BorelSpace M] in
private theorem tube_lines {μ : Measure M} (C : CollaredTangentAtlas I μ)
    (hL : FastDisk I F t x L) (hR : 0 < R) :
    ∃ ρ > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ y ∈ Tube F t ρ x,
      ∃ g : ℝ → M, g 0 = x ∧ g 1 = y ∧ MapsTo g (Icc (0:ℝ) 1) (Tube F t R x) ∧
        ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, dist (g u) (g v) ≤ B * dist u v := by
  obtain ⟨e,he,_⟩ := hL.control
  have hx : L.param 0 = x := hL.center
  obtain ⟨d,hd,B,hB,hbound⟩ := immersedLeaf_param_lip C L 0
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds _ hd)
    (tube_preimage_mem_of_leafControl he hR))
  obtain ⟨ρ,hρ,hs⟩ := tube_subset_image_of_leafControl he (ball_mem_nhds _ hr)
  rw [← hx]
  refine ⟨ρ/2,half_pos hρ,B*r,mul_nonneg hB hr.le,?_⟩
  intro y hy
  obtain ⟨w,hw,rfl⟩ := hs _ (half_pos hρ) (half_lt_self hρ) hy
  have hu (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : u • w ∈ ball 0 r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt (mem_ball_zero_iff.mp hw)
  refine ⟨fun u => L.param (u • w),by simp,by simp,fun u h => (hsub (hu u h)).2,?_⟩
  intro u h v h'
  refine (hbound _ (hsub (hu u h)).1 _ (hsub (hu v h')).1).trans ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm, mul_assoc, mul_comm r]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le (norm_nonneg _)) hB

set_option maxHeartbeats 1000000 in
theorem ae_tube_paths {σ a s : ℝ} (f : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hs : σ < t) (ha : t < a)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I f x ∩ Ioi σ) a) (hs' : s < a) :
    ∀ᵐ x ∂μ, ∃ R > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ y ∈ Tube f.toHomeomorph.toEquiv t R x,
      TubePath f.toHomeomorph.toEquiv t (Real.exp (-s * n))
        (f.toHomeomorph.toEquiv.symm^[n] x) (f.toHomeomorph.toEquiv.symm^[n] y) := by
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt ha hs')
  obtain ⟨htr,hsr⟩ := max_lt_iff.mp hr
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g,hg.continuous,hmetric⟩
  obtain ⟨C⟩ := exists_collaredTangentAtlas I μ
  obtain ⟨d,_,hd⟩ := fastLeaf_gap_control f μ he ht hs ha hgap
  filter_upwards [hd,ae_tube_contraction f μ he ht hs hgap htr hr'] with x hx hx'
  obtain ⟨L,_,hL⟩ := hx
  obtain ⟨R,hR,K,hK,hcon⟩ := hx'
  obtain ⟨ρ,hρ,B,hB,hlines⟩ := tube_lines C hL hR
  refine ⟨ρ,hρ,?_⟩
  have hlim := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hsr))
  filter_upwards [hlim.eventually (eventually_ge_atTop (K*B))] with n hn y hy
  obtain ⟨p,h₀,h₁,hp,hpl⟩ := hlines y hy
  let T := f.toHomeomorph.toEquiv
  refine ⟨fun v => T.symm^[n] (p v),congrArg (T.symm^[n]) h₀,congrArg (T.symm^[n]) h₁,?_⟩
  intro u hu v hv i
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
  have hscale : K * B * Real.exp (-r * ((i:ℝ) + n)) ≤
      Real.exp (-s * n) * Real.exp (-t * i) := by
    refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
    simp only [Function.comp_apply, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right htr.le (Nat.cast_nonneg i : 0 ≤ (i:ℝ))]
  refine (hcon _ (hp hu) _ (hp hv) (i+n)).trans ?_
  rw [Nat.cast_add]
  calc
    _ ≤ K * (B * dist u v) * Real.exp (-r * ((i:ℝ) + n)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpl u hu v hv) hK.le)
        (Real.exp_pos _).le
    _ = K * B * Real.exp (-r * ((i:ℝ) + n)) * dist u v := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hscale dist_nonneg).trans_eq (by ring)

end InvariantGraphs
