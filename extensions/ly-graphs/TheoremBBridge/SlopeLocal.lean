import TheoremBBridge.SlopeAt
import PesinBridge.CLengthTopology

/-!
# Local coverage of the intrinsic ball

Use the tube topology in one dimension. A continuous injective
parameter through the center covers an open neighborhood on both
sides. This avoids assuming the ambient leaf is embedded.
-/

open Set Filter InvariantGraphs SmoothDynamics.GrowthTransport
open scoped Topology

namespace LedrappierYoung.StrongArc.ArcMap

private theorem interval_nhds {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn g (Icc (-r) r)) (hi : InjOn g (Icc (-r) r)) (hg : g 0 = 0) :
    g '' Icc (-r) r ∈ 𝓝 0 := by
  have hh (a : ℝ) (ha : |a| = r) : 0 < |g a| := by
    refine abs_pos.mpr (fun he => ?_)
    have hx := hi (abs_le.mp ha.le) (abs_le.mp (by simpa using hr.le : |(0:ℝ)| ≤ r))
      (he.trans hg.symm)
    exact hr.ne (by simpa [hx] using ha)
  have hl := hh (-r) (by rw [abs_neg, abs_of_pos hr])
  have hu := hh r (abs_of_pos hr)
  filter_upwards [continuous_abs.continuousAt.eventually
    (gt_mem_nhds (by simpa using lt_min hl hu : |(0:ℝ)| < min |g (-r)| |g r|))] with z hz
  obtain ⟨s, hs, he⟩ := interval_cover hr hc hi hg
    (le_min_iff.mp hz.le).1 (le_min_iff.mp hz.le).2
  exact ⟨s, abs_le.mp hs, he⟩

variable {X U : Type} [MetricSpace X] {f : X ≃ X} {x : X} {arc : X → ℝ → X}
    {τ t a : ℝ} {u : X → ℝ} (C : ArcMap f arc τ u)
    [NormedAddCommGroup U] [NormedSpace ℝ U] {P : U → X}

/-- A one-dimensional intrinsic parametrization suffices. It need not
agree with the arc coordinate up to a smooth reparametrization. -/
theorem covers_of_tube (hu : ∀ z, 1 ≤ u z) (ht : 0 < t) (hta : t < a)
    (hx : HasRate (fun n => pastProduct f u n x) a)
    (hl : ∀ᶠ s in 𝓝 0, |s| ≤ C.B * dist x (arc x s))
    (h0 : P 0 = x) (hp : Function.Injective P) (hP : TubeTopology f t P)
    (hball : ∀ W ∈ 𝓝 (0 : U), ∃ r > (0:ℝ), leafBall f t r x ⊆ P '' W)
    (e : U ≃L[ℝ] ℝ) : C.CoversAt t x := by
  let b : ℝ → U := Function.invFun P ∘ arc x
  have hb0 : b 0 = 0 := by
    unfold b
    rw [Function.comp_apply, C.origin, ← h0, Function.leftInverse_invFun hp 0]
  have hlocal : ∀ᶠ s in 𝓝 0, |s| ≤ C.r ∧ P (b s) = arc x s ∧ |s| ≤ C.B * dist x (arc x s) := by
    obtain ⟨R,hR,hh⟩ := (hP 0).1 _ univ_mem
    have htc := C.tube (s := 0) hu ht hta hx (by simpa using C.hr.le) R hR
    rw [h0] at hh
    rw [C.origin, nhdsWithin_eq_nhds.2 (Icc_mem_nhds (neg_neg_of_pos C.hr) C.hr)] at htc
    filter_upwards [htc, hl, Icc_mem_nhds (neg_neg_of_pos C.hr) C.hr] with s hs hs' hs''
    obtain ⟨w, _, hw⟩ := hh hs
    exact ⟨abs_le.mpr hs'', Function.invFun_eq ⟨w,hw⟩, hs'⟩
  obtain ⟨δ, hd, hd'⟩ := Metric.mem_nhds_iff.mp hlocal
  let r := δ / 2
  have hr : 0 < r := half_pos hd
  have hs (s : ℝ) (h : s ∈ Icc (-r) r) :
      |s| ≤ C.r ∧ P (b s) = arc x s ∧ |s| ≤ C.B * dist x (arc x s) := by
    apply hd'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr h).trans_lt (half_lt_self hd)
  have hsub : Icc (-r) r ⊆ Icc (-C.r) C.r := fun s h => abs_le.mp (hs s h).1
  have hb : ContinuousOn b (Icc (-r) r) := by
    intro s h
    rw [ContinuousWithinAt, tendsto_def]
    intro W hW
    obtain ⟨R,hR,hh⟩ := (hP (b s)).1 W hW
    rw [(hs s h).2.1] at hh
    filter_upwards [self_mem_nhdsWithin,
      (C.tube hu ht hta hx (hs s h).1 R hR).filter_mono (nhdsWithin_mono s hsub)] with z hz hz'
    obtain ⟨w,hw,he⟩ := hh hz'
    change b z ∈ W
    exact hp (he.trans (hs z hz).2.1.symm) ▸ hw
  have hi : InjOn (⇑e ∘ b) (Icc (-r) r) := by
    intro s h z hz he
    refine C.embedded x (hsub h) (hsub hz) ?_
    rw [← (hs s h).2.1, ← (hs z hz).2.1, e.injective he]
  have hn := interval_nhds hr (e.continuous.comp_continuousOn hb) hi
    (by rw [Function.comp_apply, hb0, map_zero])
  have hmem : e ⁻¹' ((⇑e ∘ b) '' Icc (-r) r) ∈ 𝓝 (0:U) :=
    e.continuous.continuousAt (by rwa [map_zero])
  obtain ⟨ρ,hρ,hb'⟩ := hball _ hmem
  refine ⟨ρ, hρ, fun z _ hz y hy => ?_⟩
  obtain ⟨w, ⟨s,h,he⟩, hw⟩ := hb' (leafBall_mono hz hy)
  have he' : arc x s = y := (hs s h).2.1.symm.trans ((congrArg P (e.injective he)).trans hw)
  refine ⟨s, (hs s h).2.2.trans ?_, he'⟩
  rw [he']
  exact mul_le_mul_of_nonneg_left (leafBall_dist_lt hy).le C.pos.le

end LedrappierYoung.StrongArc.ArcMap
