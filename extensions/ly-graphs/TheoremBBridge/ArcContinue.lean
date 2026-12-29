import TheoremBBridge.SlopeArcSpeed

/-!
# Continuing a local change of parameter along a closed arc

A strict bound on the derivative at each coincidence is enough. Different
coincidences may use unrelated local changes of parameter.
-/

open Set Filter Metric
open scoped Topology

namespace LedrappierYoung.StrongArc

private theorem arc_step {p : ℝ → ℝ} {x : ℝ} (hp : DifferentiableAt ℝ p x)
    (h : ‖deriv p x‖ < 1) :
    ∀ᶠ y in 𝓝 x, |p y - p x| ≤ |y - x| := by
  filter_upwards [hp.hasDerivAt.isLittleO.def (sub_pos.mpr h)] with y hy
  change ‖p y - p x - (y - x) • deriv p x‖ ≤ (1 - ‖deriv p x‖) * ‖y - x‖ at hy
  have h₂ := norm_sub_norm_le (p y - p x) ((y - x) • deriv p x)
  rw [norm_smul] at h₂
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  linarith only [h₂, hy]

/-- A locally contracting reparametrization at every interior coincidence
continues the inclusion to both endpoints, with control of the parameter. -/
theorem arc_continue {X : Type} [MetricSpace X] {a b : ℝ → X} {r : ℝ}
    (hr : 0 < r) (ha : ContinuousOn a (Icc (-r) r)) (hb : ContinuousOn b (Icc (-r) r))
    (h0 : a 0 = b 0)
    (hl : ∀ s t : ℝ, |s| < r → |t| < r → a s = b t →
      ∃ p : ℝ → ℝ, p s = t ∧ DifferentiableAt ℝ p s ∧ ‖deriv p s‖ < 1 ∧ a =ᶠ[𝓝 s] b ∘ p) :
    ∀ s : ℝ, |s| ≤ r → ∃ t : ℝ, |t| ≤ |s| ∧ a s = b t := by
  let A := Icc (-r) r
  let Q := (A ×ˢ A) ∩ {z : ℝ × ℝ | |z.2| ≤ |z.1|}
  let D := {z ∈ Q | a z.1 = b z.2}
  let S := Prod.fst '' D
  have hQ : IsClosed Q := (isClosed_Icc.prod isClosed_Icc).inter
    (isClosed_le continuous_snd.abs continuous_fst.abs)
  have hu : ContinuousOn (fun z : ℝ × ℝ => a z.1) Q :=
    ha.comp continuous_fst.continuousOn (fun _ hz => hz.1.1)
  have hv : ContinuousOn (fun z : ℝ × ℝ => b z.2) Q :=
    hb.comp continuous_snd.continuousOn (fun _ hz => hz.1.2)
  have hD : IsCompact D := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (hQ.isClosed_eq hu hv) (fun _ hz => hz.1.1)
  have hS : IsClosed S := (hD.image continuous_fst).isClosed
  have mem (x : ℝ) : x ∈ S ↔ |x| ≤ r ∧ ∃ t : ℝ, |t| ≤ |x| ∧ a x = b t := by
    constructor
    · rintro ⟨⟨x, t⟩, hxt, rfl⟩
      exact ⟨abs_le.mpr hxt.1.1.1, t, hxt.1.2, hxt.2⟩
    · rintro ⟨hx, t, ht, he⟩
      exact ⟨(x, t), ⟨⟨⟨abs_le.mp hx, abs_le.mp (ht.trans hx)⟩, ht⟩, he⟩, rfl⟩
  have hz : 0 ∈ S := (mem 0).mpr ⟨by simpa using hr.le, 0, le_rfl, h0⟩
  have grow (x : ℝ) (hx : x ∈ S) (hxr : |x| < r) :
      ∀ᶠ y in 𝓝 x, |y| = |x| + |y - x| → y ∈ S := by
    obtain ⟨_, t, ht, hxt⟩ := (mem x).mp hx
    obtain ⟨p, hp, hd, hh, he⟩ := hl x t hxr (ht.trans_lt hxr) hxt
    have hrx := continuous_abs.continuousAt.eventually (gt_mem_nhds hxr)
    filter_upwards [he, arc_step hd hh, hrx] with y hy hy' hyr heq
    refine (mem y).mpr ⟨le_of_lt hyr, p y, ?_, hy⟩
    rw [hp] at hy'
    linarith only [abs_sub_abs_le_abs_sub (p y) t, hy', ht, heq]
  have right : Icc 0 r ⊆ S := by
    apply (hS.inter isClosed_Icc).Icc_subset_of_forall_exists_gt hz
    rintro x ⟨hx, hx0, hxr⟩ y (hy : x < y)
    have hg := grow x hx (by rwa [abs_of_nonneg hx0])
    have hnear : ∀ᶠ z in 𝓝[>] x, z ∈ S ∩ Ioc x y := by
      filter_upwards [self_mem_nhdsWithin, (hg.and (gt_mem_nhds hy)).filter_mono
        nhdsWithin_le_nhds] with z (hzx : x < z) hzg
      refine ⟨hzg.1 ?_, hzx, le_of_lt hzg.2⟩
      rw [abs_of_nonneg (hx0.trans hzx.le), abs_of_nonneg hx0, abs_of_pos (sub_pos.mpr hzx)]
      ring
    exact hnear.exists
  have left : Icc (-r) 0 ⊆ S := by
    apply (hS.inter isClosed_Icc).Icc_subset_of_forall_exists_lt hz
    rintro x ⟨hx, hxr, hx0⟩ y (hy : y < x)
    have hg := grow x hx (by rw [abs_of_nonpos hx0]; linarith)
    have hnear : ∀ᶠ z in 𝓝[<] x, z ∈ S ∩ Ico y x := by
      filter_upwards [self_mem_nhdsWithin, (hg.and (lt_mem_nhds hy)).filter_mono
        nhdsWithin_le_nhds] with z (hzx : z < x) hzg
      refine ⟨hzg.1 ?_, le_of_lt hzg.2, hzx⟩
      rw [abs_of_nonpos (hzx.le.trans hx0), abs_of_nonpos hx0, abs_of_neg (sub_neg.mpr hzx)]
      ring
    exact hnear.exists
  intro s hs
  apply ((mem s).mp ?_).2
  rcases le_total 0 s with h | h
  · exact right ⟨h, (abs_le.mp hs).2⟩
  · exact left ⟨(abs_le.mp hs).1, h⟩

end LedrappierYoung.StrongArc
