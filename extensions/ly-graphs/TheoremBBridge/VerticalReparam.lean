import TheoremBBridge.VerticalJet

/-!
# Uniform intervals for the height parameter

Each curve uses its own local inverse. The lower derivative bound
and the common length of the parameter interval are the only quantities
used in choosing a common interval of heights.
-/

open Filter Set Metric
open scoped Topology ContDiff

namespace LedrappierYoung.Vertical

noncomputable section

namespace HeightParameter

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z : V →L[ℝ] ℝ} {γ : ℝ → V} {g : ℝ → ℝ} {s r R k : ℝ}


set_option maxHeartbeats 1500000 in
theorem reparam {q : V} {t : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hR : 0 < R) (hsmall : 4*R < k*(r/2))
    (ht : t ∈ Icc (-R) R) (ht' : z (γ 0 - q) = t)
    (h : ∀ a ∈ Ioo (-r) r, ContDiffAt ℝ 2 γ a ∧ k ≤ |z (deriv γ a)|) :
    ∃ δ : ℝ → V, ContDiff ℝ 2 δ ∧ δ t = γ 0 ∧
      ∀ s ∈ Ioo (-(2*R)) (2*R), ∃ a ∈ Ioo (-r) r,
        δ s = γ a ∧ z (δ s - q) = s ∧ deriv δ s = velocity z (deriv γ a) ∧
        deriv (deriv δ) s = acceleration z (deriv γ a) (deriv (deriv γ) a) := by
  let u (a : ℝ) := z (γ a - q)
  let v (a : ℝ) := z (deriv γ a)
  have hi : Icc (-(r/2)) (r/2) ⊆ Ioo (-r) r := by
    rintro a ⟨ha,hb⟩
    constructor <;> linarith
  have hd (a : ℝ) (ha : a ∈ Icc (-(r/2)) (r/2)) :
      HasDerivAt u (v a) a ∧ k ≤ |v a| := by
    obtain ⟨hγ,hz⟩ := h _ (hi ha)
    exact ⟨z.hasFDerivAt.comp_hasDerivAt a
      ((hγ.differentiableAt (by decide)).hasDerivAt.sub_const q),hz⟩
  obtain ⟨g,hg,hg'⟩ := ArcInverse.exists_inverse (half_pos hr) hk hd
  have hu : u 0 = t := ht'
  rw [hu] at hg hg'
  have hu' (s : ℝ) (hs : s ∈ Ioo (-(3*R)) (3*R)) :=
    hg' s (by constructor <;> linarith [hs.1,hs.2,ht.1,ht.2])
  have hsmooth (s : ℝ) (hs : s ∈ Ioo (-(3*R)) (3*R)) :
      ContDiffAt ℝ 2 (γ ∘ g) s := by
    obtain ⟨hm,_,hd'⟩ := hu' s hs
    have hγ := (h _ (hi hm)).1
    apply hγ.comp
    apply inverse_smooth (u := u) _ (hd _ hm).1
      (abs_pos.mp (hk.trans_le (hd _ hm).2)) hd'.continuousAt
    · exact (isOpen_Ioo.eventually_mem hs).mono (fun a ha => (hu' a ha).2.1)
    · exact z.contDiff.contDiffAt.comp _ (hγ.sub contDiffAt_const)
  obtain ⟨δ,hδ,he⟩ := smooth_extension (show 0 < 2*R by positivity)
    (show 2*R < 3*R by linarith) hsmooth
  refine ⟨δ,hδ,?_,?_⟩
  · rw [he (show t ∈ Ioo (-(2*R)) (2*R) by constructor <;> linarith [ht.1,ht.2]),
      Function.comp_apply,hg]
  intro s hs
  have hh : Ioo (-(2*R)) (2*R) ⊆ Ioo (-(3*R)) (3*R) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  obtain ⟨hm,hu'',hd'⟩ := hu' s (hh hs)
  have he' : δ =ᶠ[𝓝 s] γ ∘ g := (isOpen_Ioo.eventually_mem hs).mono (fun _ ha => he ha)
  refine ⟨g s,hi hm,he hs,?_,?_,acceleration_eq he' ?_⟩
  · rw [he hs]
    exact hu''
  · exact ((((h _ (hi hm)).1.differentiableAt (by decide)).hasDerivAt.scomp s hd').congr_of_eventuallyEq he').deriv
  · filter_upwards [isOpen_Ioo.mem_nhds (hh hs)] with a ha
    obtain ⟨ha',_,ha''⟩ := hu' a ha
    exact ⟨(h _ (hi ha')).1,abs_pos.mp (hk.trans_le (h _ (hi ha')).2),ha''⟩

end HeightParameter
end
end LedrappierYoung.Vertical
