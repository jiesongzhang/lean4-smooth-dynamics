import TheoremBBridge.SlopeInverse
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# An inverse parameter without an orientation choice

A lower bound for the absolute derivative gives injectivity by the mean
value theorem. The intermediate value theorem then gives a full interval
in the image on either side of the initial point.
-/

open Set Filter LedrappierYoung.StrongArc
open scoped Topology ContDiff

namespace LedrappierYoung.Vertical

noncomputable section

namespace ArcInverse

variable {u v : ℝ → ℝ} {r k x y : ℝ}


private theorem sep (hc : ContinuousOn u (Icc (-r) r))
    (h : ∀ s ∈ Icc (-r) r, HasDerivAt u (v s) s ∧ k ≤ |v s|)
    (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r) (hxy : x < y) :
    k * (y-x) ≤ |u y - u x| := by
  have hi : Icc x y ⊆ Icc (-r) r := Icc_subset_Icc hx.1 hy.2
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope u v hxy (hc.mono hi)
    (fun z hz => (h z (hi (Ioo_subset_Icc_self hz))).1)
  have hh := (h s (hi (Ioo_subset_Icc_self hs))).2
  rw [he, abs_div, abs_of_pos (sub_pos.mpr hxy)] at hh
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp hh

private theorem between (hr : 0 < r) (hc : ContinuousOn u (Icc (-r) r))
    (hi : InjOn u (Icc (-r) r)) :
    u 0 ∈ uIcc (u (-r)) (u r) := by
  have hm : -r ≤ (0:ℝ) := neg_nonpos.mpr hr.le
  have hl : Icc (-r) 0 ⊆ Icc (-r) r := Icc_subset_Icc_right hr.le
  have hu : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc_left hm
  have hn : u r ∉ uIcc (u (-r)) (u 0) := by
    intro h
    obtain ⟨z,hz,he⟩ := (hc.mono hl).surjOn_uIcc (left_mem_Icc.mpr hm)
      (right_mem_Icc.mpr hm) h
    have he' := hi (hl hz) (hu (right_mem_Icc.mpr hr.le)) he
    linarith [hz.2]
  have hm' : u (-r) ∉ uIcc (u 0) (u r) := by
    intro h
    obtain ⟨z,hz,he⟩ := (hc.mono hu).surjOn_uIcc (left_mem_Icc.mpr hr.le)
      (right_mem_Icc.mpr hr.le) h
    have he' := hi (hu hz) (hl (left_mem_Icc.mpr hm)) he
    linarith [hz.1]
  rw [mem_uIcc] at hn hm' ⊢
  grind

theorem contains (hr : 0 < r) (hk : 0 < k)
    (h : ∀ s ∈ Icc (-r) r, HasDerivAt u (v s) s ∧ k ≤ |v s|) :
    InjOn u (Icc (-r) r) ∧ Icc (u 0 - k*r) (u 0 + k*r) ⊆ u '' Icc (-r) r := by
  have hc : ContinuousOn u (Icc (-r) r) :=
    fun s hs => (h _ hs).1.continuousAt.continuousWithinAt
  have hi : InjOn u (Icc (-r) r) := by
    intro a ha b hb he
    rcases lt_trichotomy a b with hab | hab | hab
    · have hle := sep hc h ha hb hab
      rw [he,sub_self,abs_zero] at hle
      exact ((mul_pos hk (sub_pos.mpr hab)).not_ge hle).elim
    · exact hab
    · have hle := sep hc h hb ha hab
      rw [he,sub_self,abs_zero] at hle
      exact ((mul_pos hk (sub_pos.mpr hab)).not_ge hle).elim
  have hz : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have hm := left_mem_Icc.mpr (neg_le_self hr.le)
  have hp := right_mem_Icc.mpr (neg_le_self hr.le)
  have h₁ := sep hc h hm hz (neg_neg_of_pos hr)
  have h₂ := sep hc h hz hp hr
  refine ⟨hi, Subset.trans ?_ (hc.surjOn_uIcc hm hp)⟩
  intro t ht
  rw [mem_uIcc]
  rcases mem_uIcc.mp (between hr hc hi) with h' | h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h'.1)] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr h'.2)] at h₂
    left
    constructor <;> linarith [ht.1, ht.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr h'.2)] at h₁
    rw [abs_of_nonpos (sub_nonpos.mpr h'.1)] at h₂
    right
    constructor <;> linarith [ht.1, ht.2]

theorem exists_inverse (hr : 0 < r) (hk : 0 < k)
    (h : ∀ s ∈ Icc (-r) r, HasDerivAt u (v s) s ∧ k ≤ |v s|) :
    ∃ g : ℝ → ℝ, g (u 0) = 0 ∧ ∀ t ∈ Ioo (u 0 - k*r) (u 0 + k*r),
      g t ∈ Icc (-r) r ∧ u (g t) = t ∧ HasDerivAt g (v (g t))⁻¹ t := by
  obtain ⟨hi,hsub⟩ := contains hr hk h
  let g := Function.invFunOn u (Icc (-r) r)
  have hm (t : ℝ) (ht : t ∈ Icc (u 0 - k*r) (u 0 + k*r)) :
      g t ∈ Icc (-r) r ∧ u (g t) = t :=
    ⟨Function.invFunOn_mem (hsub ht), Function.invFunOn_eq (hsub ht)⟩
  have h0 := hm _ (show u 0 ∈ Icc (u 0 - k*r) (u 0 + k*r) by
    constructor <;> linarith [mul_pos hk hr])
  refine ⟨g, hi h0.1 ⟨neg_nonpos.mpr hr.le,hr.le⟩ h0.2, fun t ht => ?_⟩
  have hh := hm t (Ioo_subset_Icc_self ht)
  have he : ∀ᶠ s in 𝓝 t, |g s| ≤ r ∧ u (g s) = s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    obtain ⟨ha,hb⟩ := hm s (Ioo_subset_Icc_self hs)
    exact ⟨abs_le.mpr ha,hb⟩
  have hc : ContinuousOn u (Icc (-r) r) :=
    fun s hs => (h _ hs).1.continuousAt.continuousWithinAt
  have hg := continuousAt_parameter hc hi (he.mono fun _ hq => hq.1)
    (show ContinuousAt (u ∘ g) t from continuousAt_id.congr (show id =ᶠ[𝓝 t] u ∘ g from he.mono fun _ hq => hq.2.symm))
  exact ⟨hh.1, hh.2, (h _ hh.1).1.of_local_left_inverse hg
    (abs_pos.mp (hk.trans_le (h _ hh.1).2)) (he.mono fun _ hq => hq.2)⟩

end ArcInverse
end
end LedrappierYoung.Vertical
