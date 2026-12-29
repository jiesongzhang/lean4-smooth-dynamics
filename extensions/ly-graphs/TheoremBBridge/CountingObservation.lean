import TheoremBBridge.CountingMarker

/-!
# Finite observations on positive patches

The same finite observation has two properties. Its entire history
agrees locally with the prescribed terminal label. Its finite words
give a contracting estimate with an exponentially small terminal error
on a positive patch. The construction only uses one time direction.
-/

open MeasureTheory Filter Metric Set LedrappierYoung LedrappierYoung.Recurrent
open SmoothDynamics.Subordinate
open scoped NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X}
    {K G : Set X} {L L' : ℝ≥0} {r t a β : ℝ} {N : ℕ} {A : Label X}

omit [BorelSpace X] in
private theorem finite_of_mesh {I : Type} [MeasurableSpace I] [StandardBorelSpace I]
    [Countable I] {w : X → I} (hlip : LipschitzWith L T.symm)
    (ht : Measurable T) (hi : Ergodic T.symm μ)
    (hm : MeasurableSet G) (hg : 0 < μ G) (hr : 0 < r) (ht' : 0 < t) (ha : 0 < a)
    (H : TubeWindows T K r t a N)
    (htube : ∀ x ∈ G, ∃ z ∈ K, ∀ j : ℕ,
      dist (T.symm^[j] z) (T.symm^[j] x) ≤ r/2 * scale (-t) j)
    (hw : Measurable w) (hb : BoundedBranches T w)
    (hc : ClearPast μ T w univ β) (hd : PastDecay μ T w a)
    (hmesh : ∀ᵐ x ∂μ, GapMesh T G w (r/2 * scale (-(2*((L:ℝ)+t))) (N+1))
      (2*((L:ℝ)+t)) x) :
    ∃ (p : Block X) (S : Set X), MeasurableSet S ∧ 0 < μ S ∧
      ClearPast μ T p.read univ β ∧ PastDecay μ T p.read a ∧
      PrefixDecay T.symm S p.read (a/8) := by
  have hall := ae_all_iff.mpr fun j : ℕ =>
    (hi.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae hmesh
  obtain ⟨U, hU, hmU, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  have hgu : 0 < μ (G ∩ Uᶜ) := by
    rwa [measure_inter_conull (by rwa [compl_compl])]
  obtain ⟨p, h₁, ⟨V, hV, hv, h₂⟩, S, hS, hSm, hs, h₃⟩ :=
    finite_history ht hi hw hb (hm.inter hmU.compl) hgu
  refine ⟨p, S, hSm, hs, ?_, ?_, prefix_decay (N := N+1) hlip ha ?_⟩
  · filter_upwards [hc] with x hx
    obtain ⟨δ, hδ, h⟩ := hx
    exact ⟨δ, hδ, fun y hy hleaf hdist => h₁ x y (h y hy hleaf hdist)⟩
  · obtain ⟨W, C, hmW, hW, hmC, hC, h⟩ := hd
    exact ⟨V ∩ W, C, hV.inter hmW, hv.and hW, hmC, hC,
      fun x hx y he => h x hx.2 y (h₂ x hx.1 y he)⟩
  filter_upwards [h₃] with n hn x hx y he i hlow hhigh
  have hmx := not_not.mp (mt (@hU x) (hS hx).2)
  exact marker_comparison hr ht' hlip H htube (hS hx).1 hmx hlow hhigh.le (hn x hx y he)

/-- Use the smaller mesh required by the two estimates. The infinite
past estimate is passed to the terminal label test; the finite prefix
estimate enters the transverse counting argument. -/
theorem Direction.observation (H : Direction μ T A) (ht : Ergodic T μ)
    (hf : LipschitzWith L T) (hb : LipschitzWith L' T.symm) :
    ∃ (p : Block X) (S V : Set X) (χ : ℝ), MeasurableSet S ∧ 0 < μ S ∧
      (∀ᵐ x ∂μ, x ∈ V) ∧ SameGerm μ V A (past T p.read) ∧
      0 < χ ∧ PrefixDecay T.symm S p.read χ := by
  obtain ⟨m, π, P, J, K, r, t, a, N, β, hπ, hj, hK, hk, hr, ht', ha, htβ, hw, htest⟩ := H
  have hi : Ergodic T.symm μ :=
    Ergodic.symm (e := ⟨T, ht.measurable, hb.continuous.measurable⟩) ht
  obtain ⟨G, hm, hg, htube, hclear⟩ :=
    marker_tube hi.toMeasurePreserving hb.continuous hK hk (half_pos hr) ht' htβ
  obtain ⟨ε, D, he, hd, hdecay⟩ := marker_decay hi hb hm hg hr ht' ha hw htube
  let D' := 2*((L':ℝ)+t)
  let ε' := r/2 * scale (-D') (N+1)
  have he' : 0 < ε' := mul_pos (half_pos hr) (scale_pos _ _)
  obtain ⟨w, hw', hbr, hc, hmesh⟩ := marker_grid hi hf hπ hj hm hg (ht'.trans htβ)
    hclear (lt_min he he') (hd.trans_le (le_max_left D D'))
  have h₀ : ∀ᵐ x ∂μ, GapMesh T G w (min ε ε') (max D D') x := hmesh
  have h₁ := h₀.mono fun _ h => h.weaken (min_le_left _ _) he (le_max_left _ _)
  have h₂ := h₀.mono fun _ h => h.weaken (min_le_right _ _) he' (le_max_right _ _)
  obtain ⟨p, S, hmS, hs, hc', hd', hf'⟩ := finite_of_mesh hb ht.measurable hi hm hg hr ht'
    ha hw htube hw' hbr hc (hdecay w h₁) h₂
  obtain ⟨V, hv, hagree⟩ := htest p a ha hc' hd'
  exact ⟨p, S, V, a/8, hmS, hs, hv, hagree, by positivity, hf'⟩

end InvariantGraphs.TwoSided.Counting
