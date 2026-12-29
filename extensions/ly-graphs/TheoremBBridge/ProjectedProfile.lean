import TheoremBBridge.SpectralProfile
import TheoremBBridge.LeafSpectrum

/-!
# Comparing a projected atom with a repeated base level

For a master rate c, choose r just below c with no base exponent
in the half-open interval [r,c). A projected fast pair is r-fast.
The base gap theorem raises the rate past the threshold of the
base label. Above the top base exponent the two projections coincide.
-/

open MeasureTheory Set Filter Manifold Bundle
open SmoothDynamics.FastLeaves
open InvariantGraphs InvariantGraphs.SpectralOrder
open scoped NNReal

namespace LedrappierYoung

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X ≃ X} {F : Y ≃ Y}
    {C : Label Y} {A : Label X} {c t : ℝ}
    {k : ℕ} {lam : Fin k → ℝ} {proj : Y → X} {K : ℝ≥0}

theorem FastPartition.local_leaf (H : FastPartition ν F c C) (ht : t < c) :
    ∃ V : Set Y, (∀ᵐ z ∂ν, z ∈ V) ∧ ∀ᵐ z ∂ν, ∃ ε : ℝ, 0 < ε ∧
      ∀ w ∈ V, dist z w < ε → C.l z = C.l w → w ∈ leaf F t z := by
  obtain ⟨V, b, hV, _, hb, _, h⟩ := H
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt hb ht)
  refine ⟨V, hV, ?_⟩
  filter_upwards [h a (max_lt_iff.mp ha).1 ha'] with z hz
  obtain ⟨D, ε, hD, hε, hctrl⟩ := hz
  refine ⟨ε, hε, fun w hw hd he => mem_iff_exp_bound.mpr
    ⟨a, (max_lt_iff.mp ha).2, D, hD.le, .of_forall fun n => ?_⟩⟩
  rw [mul_comm (-a)]
  exact hctrl w hw hd he n

/-- The open interval below a rate in the master list may contain
several other master rates. Only the base spectrum is relevant here. -/
theorem cutoff_below (lam : Fin k → ℝ) (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ r < c ∧ ∀ j, lam j < c → lam j < r := by
  classical
  let s := insert (0 : ℝ) ((Finset.univ.image lam).filter fun v => v < c)
  have hs : (0 : ℝ) ∈ s := Finset.mem_insert_self _ _
  let a := s.max' ⟨0, hs⟩
  have ha : a < c := by
    rcases Finset.mem_insert.mp (s.max'_mem ⟨0, hs⟩) with he | h
    · exact he.trans_lt hc
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨r, hr, hr'⟩ := exists_between ha
  refine ⟨r, (s.le_max' _ hs).trans_lt hr, hr', fun j hj => ?_⟩
  exact (s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem lam (Finset.mem_univ j), hj⟩))).trans_lt hr

variable [BorelSpace Y] [StandardBorelSpace Y] [SecondCountableTopology Y]
    [IsFiniteMeasure ν]

/-- Comparison with the highest reached level, even when the upper
exponent is absent downstairs. -/
theorem LeafSpectrum.observed (S : LeafSpectrum μ T (range lam))
    (hp : MeasurePreserving proj ν μ) (h : Function.Semiconj proj F T)
    (hl : LipschitzWith K proj) (hi : Continuous T.symm)
    (hc : 0 < c) (H : FastPartition ν F c C)
    (hmin : IsLeast (range lam ∩ Ici c) t) (G : FastPartition μ T t A) :
    ∀ᵐ z ∂ν, 0 < (C.law ν z).real {w | A.l (proj w) = A.l (proj z)} := by
  obtain ⟨r, hr, hr', hgap⟩ := cutoff_below lam hc
  obtain ⟨V, hV, hv⟩ := H.local_leaf hr'
  obtain ⟨W, b, hW, _, hb, hs, _⟩ := G
  have hrt := hr'.trans_le (show c ≤ t from hmin.1.2)
  have hmin' : IsLeast (range lam ∩ Ici r) t := by
    refine ⟨⟨hmin.1.1, hrt.le⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact hmin.2 ⟨mem_range_self _, le_of_not_gt fun hlt => (hgap j hlt).not_ge hj⟩
  refine FastProjection.observed_of_leaf_inclusion hp h hl hi hV hW hv
    (S.improve r b t hr hmin' hrt hb) ?_
  filter_upwards [hs] with x hx
  obtain ⟨δ, hδ, hsub, _⟩ := hx
  refine ⟨δ, hδ, fun y hy hleaf htube => hsub y hy hleaf fun n => ?_⟩
  rw [scale, mul_comm (n : ℝ)]
  exact htube n

variable [StandardBorelSpace X]

/-- In the initial run of skipped levels the base observation is the
point itself. In particular, this applies to an empty positive flag. -/
theorem LeafSpectrum.observed_point (S : LeafSpectrum μ T (range lam))
    (hp : MeasurePreserving proj ν μ) (h : Function.Semiconj proj F T)
    (hl : LipschitzWith K proj) (hi : Continuous T.symm)
    (hc : 0 < c) (H : FastPartition ν F c C) (hall : ∀ i, lam i < c) :
    ∀ᵐ z ∂ν, 0 < (C.law ν z).real {w | proj w = proj z} := by
  obtain ⟨r, hr, hr', hgap⟩ := cutoff_below lam hc
  obtain ⟨V, hV, hv⟩ := H.local_leaf hr'
  obtain ⟨W, hW, hw⟩ := S.above r hr (by rintro _ ⟨j, rfl⟩; exact hgap j (hall j))
  refine FastProjection.observed_of_leaf_inclusion (B := Fast.points X)
    hp h hl hi hV hW hv (.of_forall fun _ => Subset.rfl) ?_
  exact hw.mono fun _ hx => ⟨1, zero_lt_one, fun y hy hleaf _ => hx y hy hleaf⟩

end LedrappierYoung
