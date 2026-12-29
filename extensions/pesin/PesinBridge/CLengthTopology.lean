import PesinBridge.CLengthLift
import PesinBridge.CLengthDisk
import PesinBridge.GapTopology
import PesinBridge.TubeLeaf
import Mathlib.Topology.Order.IntermediateValue

/-!
# The intrinsic ball has the topology of the immersed fast leaf

A short path cannot leave a fixed parameter neighborhood: crossing
its boundary sphere would cost a definite amount in ambient distance.
The opposite inclusion uses Lipschitz control of the immersion along
straight segments in parameter space. Both arguments work on every
branch and do not require that the whole leaf be embedded.
-/

open Set Metric Bundle MeasureTheory Filter Topology
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin

namespace InvariantGraphs

section Parameters

variable {X U : Type*} [MetricSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {P : U → X} {r : ℝ} {u : U}

omit [NormedSpace ℝ U] in
/-- Continuous parametrizations of a compact boundary sphere keep it
away from the image of an interior point, by injectivity. -/
theorem parametricBall_subset_image [ProperSpace U] (hc : Continuous P)
    (hi : Function.Injective P) {W : Set U} (hW : W ∈ 𝓝 u) :
    ∃ r > (0:ℝ), parametricBall P r u ⊆ P '' W := by
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hW
  have hs : IsClosed (P '' sphere u d) := ((isCompact_sphere u d).image hc).isClosed
  have hn : P u ∉ P '' sphere u d := by
    rintro ⟨v,hv,he⟩
    have h := hi he
    rw [mem_sphere,h,dist_self] at hv
    exact hd.ne hv
  obtain ⟨ρ,hρ,hout⟩ := Metric.mem_nhds_iff.mp (hs.isOpen_compl.mem_nhds hn)
  refine ⟨ρ,hρ,?_⟩
  rintro y ⟨g,h₀,rfl,hg,L,hL,hl,hle⟩
  refine ⟨g 1, hsub ?_, rfl⟩
  by_contra h
  have hm : d ∈ Icc (dist (g 0) u) (dist (g 1) u) :=
    ⟨by rw [h₀,dist_self]; exact hd.le, not_lt.mp (mt mem_ball.mpr h)⟩
  obtain ⟨w,hw,hgw⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn (fun t => dist (g t) u) (Icc (0:ℝ) 1) from fun t ht => (hg t ht).dist continuousWithinAt_const) hm
  have hle' := hle w hw 0 (left_mem_Icc.mpr zero_le_one)
  rw [h₀, Real.dist_eq, sub_zero, abs_of_nonneg hw.1] at hle'
  have hdist : dist (P (g w)) (P u) < ρ :=
    hle'.trans_lt ((mul_le_of_le_one_right hL hw.2).trans_lt hl)
  exact hout (mem_ball.mpr hdist) ⟨g w,mem_sphere.mpr hgw,rfl⟩

theorem parametricBall_nhds (hr : 0 < r)
    (hlip : ∃ d > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ v ∈ ball u d, ∀ w ∈ ball u d,
      dist (P v) (P w) ≤ B * dist v w) :
    P ⁻¹' parametricBall P r u ∈ 𝓝 u := by
  obtain ⟨d,hd,B,hB,hl⟩ := hlip
  have hsmall : ∀ᶠ v in 𝓝 u, B * dist v u < r :=
    (show ContinuousAt (fun v => B * dist v u) u by fun_prop).eventually_lt_const
      (by simpa using hr)
  filter_upwards [ball_mem_nhds u hd, hsmall] with v hv hs
  let g (s : ℝ) := s • (v - u) + u
  have hline (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : g s ∈ ball u d := by
    unfold g
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hs.1,← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hs.2).trans_lt (mem_ball.mp hv)
  refine ⟨g,by simp [g],by simp [g],by unfold g; fun_prop,
    B * dist v u,mul_nonneg hB dist_nonneg,hs,?_⟩
  intro a ha b hb
  refine (hl _ (hline a ha) _ (hline b hb)).trans_eq ?_
  unfold g
  rw [dist_add_right,dist_eq_norm,← sub_smul,norm_smul,← dist_eq_norm,← dist_eq_norm]
  ring

end Parameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

set_option maxHeartbeats 1000000 in
/-- The dynamically defined intrinsic balls are precisely the images
of continuous leaf paths with the indicated ambient Lipschitz bound,
and give a neighborhood basis at every point of every typical leaf. -/
theorem ae_leafBall_topology {β t a : ℝ} (f : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic f μ) (ht : 0 < t) (hta : t < a)
    (ha : ∀ᵐ x ∂μ, IsLeast (exponentsAt I f x ∩ Ici t) a) :
    ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, FastDisk I f.toHomeomorph.toEquiv t x L ∧
      TubeTopology f.toHomeomorph.toEquiv t L.param ∧
      (∀ r u, leafBall f.toHomeomorph.toEquiv t r (L.param u) = parametricBall L.param r u) ∧
      (∀ r u, leafBall f.toHomeomorph.toEquiv t r (L.param u) ⊆
        FastLeaf f.toHomeomorph.toEquiv t x) ∧
      (∀ u W, W ∈ 𝓝 u ↔ ∃ r > (0:ℝ),
        leafBall f.toHomeomorph.toEquiv t r (L.param u) ⊆ L.param '' W) := by
  obtain ⟨σ,hσ,hgap⟩ := exists_gap_below_cut f μ he ht hta ha
  obtain ⟨_,_,hd⟩ := fastLeaf_gap_control_topology f μ he ht hσ hta hgap
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g,hg.continuous,hmetric⟩
  obtain ⟨C⟩ := exists_collaredTangentAtlas I μ
  filter_upwards [hd,ae_tube_subset_fastLeaf f μ he ht hta ha] with x hx hx'
  obtain ⟨L,_,hL,hP⟩ := hx
  have hc : ∀ R, Tube f.toHomeomorph.toEquiv t R (L.param 0) ⊆ range L.param := by
    have heq : L.param 0 = x := hL.center
    rw [heq,← hL.leaf]
    exact hx'
  have hparam := hP.leafBall_eq_parametricBall L.injective hc
  refine ⟨L,hL,hP,hparam,?_,?_⟩
  · intro r u
    rw [hparam,hL.leaf]
    rintro y ⟨p,_,hp,_⟩
    exact ⟨p 1,hp⟩
  · intro u W
    constructor
    · intro hw
      obtain ⟨r,hr,hs⟩ := parametricBall_subset_image L.holder.1.continuous L.injective hw
      exact ⟨r,hr,by rw [hparam]; exact hs⟩
    · rintro ⟨r,hr,hsub⟩
      rw [hparam] at hsub
      refine mem_of_superset (parametricBall_nhds hr (immersedLeaf_param_lip C L u)) ?_
      intro v hv
      obtain ⟨w,hw,heq⟩ := hsub hv
      exact L.injective heq ▸ hw

end InvariantGraphs
