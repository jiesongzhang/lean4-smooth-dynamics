import TheoremBBridge.CountingTransverse
import TheoremBBridge.CrossWord

/-!
# Dimension addition from two compact block tests

No common past and future observation is assumed. Each observation is
constructed using a compact midpoint block and the terminal label test.
The resulting two observations may use different alphabets and rates.
Ergodicity and bi-Lipschitz continuity propagate the conclusion on one
positive patch to almost every center.
-/

open Filter MeasureTheory Metric Set LedrappierYoung
open SmoothDynamics.LocalDimension SmoothDynamics.PesinBlocks
open SmoothDynamics.Subordinate SmoothDynamicsErgodic
open scoped NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {L K : ℝ≥0}
    {d e : ℝ} {A B : Label X} {E : Set X}

/-- Local dimensions on a positive set suffice, since the inverse iterate
carrying a positive visit back to the starting point is bi-Lipschitz. -/
theorem propagate (ht : Ergodic T μ)
    (hf : LipschitzWith L T) (hb : LipschitzWith K T.symm)
    (hE : MeasurableSet E) (he : 0 < μ E) (hd : ∀ᵐ x ∂μ, x ∈ E → HasLocalDimension μ x d) :
    ∀ᵐ x ∂μ, HasLocalDimension μ x d := by
  have hi : MeasurePreserving T.symm μ μ := MeasurePreserving.symm
    ⟨T, ht.measurable, hb.continuous.measurable⟩ ht.toMeasurePreserving
  have hh := ae_all_iff.mpr fun n : ℕ =>
    (ht.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae hd
  filter_upwards [ae_frequent_visits ht hE he, hh] with x hx h
  obtain ⟨n, hn⟩ := hx.exists
  have hl : Function.LeftInverse T T.symm := T.apply_symm_apply
  have ha : AntilipschitzWith (L^n) (T.symm^[n]) := by
    refine AntilipschitzWith.of_le_mul_dist fun u v => ?_
    simpa only [hl.iterate n u, hl.iterate n v] using
      (hf.iterate n).dist_le_mul (T.symm^[n] u) (T.symm^[n] v)
  have hr : Function.LeftInverse T.symm T := T.symm_apply_apply
  have hm := HasLocalDimension.map_of_bilipschitz (h n hn) (hb.iterate n) ha
  rwa [(hi.iterate n).map_eq, hr.iterate n x] at hm

variable [CompactSpace X]

/-- The local and Hausdorff dimension identities from separate backward
and forward compact-block data. The finite observations, the chart of
positive measure, the radii, and the product mass estimates are outputs. -/
theorem Direction.exact (H : Direction μ T A) (H' : Direction μ T.symm B)
    (ht : Ergodic T μ) (hf : LipschitzWith L T) (hb : LipschitzWith K T.symm)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x d)
    (he : ∀ᵐ x ∂μ, HasLocalDimension (B.law μ x) x e) :
    InvariantGraphs.LedrappierYoung.Exact μ (d + e) := by
  have hi := hb.continuous.measurable
  have hinv : Ergodic T.symm μ := Ergodic.symm (e := ⟨T, ht.measurable, hi⟩) ht
  obtain ⟨q, U, V, b, hU, hu, hv, hq, ha', h₂⟩ := H.observation ht hf hb
  obtain ⟨p, S, W, a, hS, hs, hw, hp, ha, h₁⟩ := H'.observation hinv hb hf
  obtain ⟨E, χ, r, s, hE, hpos, hχ, hr, hs', h⟩ :=
    transverse H ht hf hb hS hs ha h₁ hU hu ha' h₂
  have hd' := transfer (M := PartitionBridge.pastLabel T hi q.meas) hv hq hd
  have he' := transfer (M := PartitionBridge.pastLabel T.symm ht.measurable p.meas) hw hp he
  have HC : Transverse E (centeredWord ht.measurable p.meas)
      (centeredWord hi q.meas) r s := by
    filter_upwards [h] with n hn x hx z hz hP hQ
    apply hn x hx z hz
    · obtain ⟨u, hu, hux, v, hv, hvz, huv⟩ := hP
      exact ⟨u, hu, hux, v, hv, hvz, fun j hj => congrFun huv ⟨j, Nat.lt_succ_of_le hj⟩⟩
    obtain ⟨u, hu, hux, v, hv, hvz, huv⟩ := hQ
    exact ⟨u, hu, hux, v, hv, hvz, fun j hj => congrFun huv ⟨j, Nat.lt_succ_of_le hj⟩⟩
  have hloc := HC.dimension (A := PartitionBridge.pastLabel T hi q.meas)
    (B := PartitionBridge.pastLabel T.symm ht.measurable p.meas) hE hχ hr hs'
    (centeredWord_le_future hi q.meas) (centeredWord_le_future ht.measurable p.meas)
    (crossWord_rates ht hi p.meas q.meas) (crossWord_rates hinv ht.measurable q.meas p.meas)
    hd' he'
  have hfull := propagate ht hf hb hE hpos hloc
  exact ⟨hfull, dimensions_of_exact hfull⟩

end InvariantGraphs.TwoSided.Counting
