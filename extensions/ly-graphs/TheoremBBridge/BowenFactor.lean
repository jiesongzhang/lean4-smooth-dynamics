import TheoremBBridge.BowenJoining
import TheoremBBridge.BowenGap

/-!
# The dimension gain and equality criterion for coordinate factors

Both coordinate projections and coordinatewise factor maps are covered.
Each directional gain is computed from the KS entropy differences of
the slow subjoinings. Equality of the Hausdorff dimensions is equivalent
to equality of all those entropy values in both filtrations, even for
joinings of zero entropy.
-/

open MeasureTheory Filter Set ErgodicTheory.Entropy ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport LedrappierYoung
open scoped Classical ENNReal

namespace InvariantGraphs.Bowen

noncomputable section

variable {ι : Type} {a b : ι → ℝ} {h k : Finset ι → ℝ} {s d : Finset ι}

section Measures

variable {X Z : Type} [MetricSpace X] [MetricSpace Z] [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z}

/-- Both exact-dimension formulas, the two nonnegative gains, and
the equality criterion for the slow subfamilies at every threshold. -/
structure Comparison (μ : Measure X) (ν : Measure Z) (a b : ι → ℝ)
    (h k : Finset ι → ℝ) (s : Finset ι) : Prop where
  upper : InvariantGraphs.LedrappierYoung.Exact μ (weighted a h s + weighted b h s)
  lower : InvariantGraphs.LedrappierYoung.Exact ν (weighted a k s + weighted b k s)
  pos : 0 ≤ weighted a h s - weighted a k s
  neg : 0 ≤ weighted b h s - weighted b k s
  formula : measureDimH μ = measureDimH ν +
    ENNReal.ofReal (weighted a h s - weighted a k s) +
    ENNReal.ofReal (weighted b h s - weighted b k s)
  equality : measureDimH μ = measureDimH ν ↔ Agrees a h k s ∧ Agrees b h k s

theorem comparison (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hl : ∀ u, k u ≤ h u) (h0 : h ∅ = k ∅) (hk : Monotone k)
    (hx : InvariantGraphs.LedrappierYoung.Exact μ (weighted a h s + weighted b h s))
    (hy : InvariantGraphs.LedrappierYoung.Exact ν (weighted a k s + weighted b k s)) :
    Comparison μ ν a b h k s := by
  obtain ⟨hu, he⟩ := weighted_compare ha hl h0 s
  obtain ⟨hv, he'⟩ := weighted_compare hb hl h0 s
  have hs := add_nonneg (weighted_nonneg ha hk s) (weighted_nonneg hb hk s)
  have hf : measureDimH μ = measureDimH ν +
      ENNReal.ofReal (weighted a h s - weighted a k s) +
      ENNReal.ofReal (weighted b h s - weighted b k s) := by
    rw [hx.2.1, hy.2.1, ← ENNReal.ofReal_add hs hu, ← ENNReal.ofReal_add (add_nonneg hs hu) hv]
    congr 1
    ring
  refine ⟨hx, hy, hu, hv, hf, ?_⟩
  rw [hf, add_assoc, ← ENNReal.ofReal_add hu hv, ← he, ← he', ← add_eq_zero_iff_of_nonneg hu hv]
  constructor
  · intro hh
    refine le_antisymm (le_of_not_gt fun hp => ?_) (add_nonneg hu hv)
    have hfin : measureDimH ν ≠ ∞ := hy.2.1.trans_ne ENNReal.ofReal_ne_top
    exact (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hp).ne').ne hh.symm
  · intro heq
    rw [heq, ENNReal.ofReal_zero, add_zero]

end Measures

namespace Coordinates

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X ≃ X}
    {Y : ι → Type} [∀ i, MetricSpace (Y i)] [∀ i, MeasurableSpace (Y i)]
    (C : Coordinates μ T Y a b)

section Projection

variable [Fintype ι] [StandardBorelSpace X] [IsProbabilityMeasure μ]
    [∀ i, CompactSpace (Y i)] [∀ i, BorelSpace (Y i)]

theorem score_empty (ht : Ergodic T μ) : C.score ∅ = 0 := by
  obtain ⟨p, hp⟩ := C.exists_observers
  rw [← C.entropy_score ht p hp]
  let U := Family.part (C.pull p) ∅
  obtain ⟨x, _, hx⟩ := (centeredWord_rates ht
    (GeometricBound.inverse_measurable ht.measurable) U.meas).exists
  have he (n : ℕ) : (centeredWord ht.measurable U.meas n).cell x = univ := by
    exact eq_univ_of_forall fun _ => funext fun _ => funext fun i =>
      (Finset.notMem_empty _ i.prop).elim
  simp_rw [he, probReal_univ] at hx
  exact neg_eq_zero.mp (tendsto_nhds_unique hx.2 (hasRate_const (zero_lt_one : (0:ℝ) < 1)).2)

/-- The two images may be encoded in arbitrary metric spaces. Their
subfamilies only need to be nested and to control the image metrics
on conull sets. -/
theorem compare_images {Z W : Type} [MetricSpace Z] [MetricSpace W]
    [MeasurableSpace Z] [MeasurableSpace W] [BorelSpace Z] [BorelSpace W]
    [SecondCountableTopology Z] [SecondCountableTopology W]
    {ν : Measure Z} {m : Measure W} [IsProbabilityMeasure ν] [IsProbabilityMeasure m]
    {φ : X → Z} {ψ : X → W} (ht : Ergodic T μ) (hd : d ⊆ s)
    (hφ : MeasurePreserving φ μ ν) (hψ : MeasurePreserving ψ μ m)
    (hu : C.Measures φ s) (hv : C.Measures ψ d) :
    Comparison ν m a b C.score (fun u => C.score (u ∩ d)) s := by
  have hm := C.score_mono ht
  refine comparison (fun i => (C.bound i).pos) (fun i => (C.bound i).inv_pos)
    (fun _ => hm Finset.inter_subset_left) (by simp) ?_ (C.exact ht hφ hu) ?_
  · exact fun _ _ h => hm (Finset.inter_subset_inter h (Finset.Subset.refl _))
  · rw [weighted_restrict _ _ hd, weighted_restrict _ _ hd]
    exact C.exact ht hψ hv

/-- Projection from a subjoining onto any smaller subjoining. The
smaller entropy profile uses precisely the coordinates retained by
the projection at each cut. -/
theorem projection (ht : Ergodic T μ) (hd : d ⊆ s) :
    Comparison (μ.map (C.project s)) (μ.map (C.project d))
      a b C.score (fun u => C.score (u ∩ d)) s := by
  let := C.project_probability s
  let := C.project_probability d
  exact C.compare_images ht hd (C.project_preserving s) (C.project_preserving d)
    (C.project_measures s) (C.project_measures d)

end Projection

variable {Z : Type} [MeasurableSpace Z] {ν : Measure Z} {U : Z ≃ Z}
    {W : ι → Type} [∀ i, MetricSpace (W i)] [∀ i, MeasurableSpace (W i)]
    (D : Coordinates ν U W a b)

/-- Each square of the factor diagram commutes. The coordinate maps
can be merely measurable. -/
structure Maps (C : Coordinates μ T Y a b) (D : Coordinates ν U W a b) where
  φ : X → Z
  ψ : ∀ i, Y i → W i
  preserves : MeasurePreserving φ μ ν
  intertwines : Function.Semiconj φ T U
  meas : Measurable U
  coord : ∀ i, Measurable (ψ i)
  comm : ∀ i, Function.Semiconj (ψ i) (C.g i) (D.g i)
  square : ∀ i x, ψ i (C.π i x) = D.π i (φ x)

variable {C D}

theorem Maps.base (F : Maps C D) (ht : Ergodic T μ) : Ergodic U ν :=
  F.preserves.ergodic_of_ergodic_semiconj ht F.meas F.intertwines

/-- The diagram restricts to every chosen coordinate set. -/
theorem Maps.factor (F : Maps C D) (s : Finset ι) :
    ∃ f : ((i : s) → Y i) → ((i : s) → W i),
      MeasurePreserving f (μ.map (C.project s)) (ν.map (D.project s)) ∧
      Function.Semiconj f (C.system s) (D.system s) := by
  let f (z : (i : s) → Y i) (i : s) := F.ψ i (z i)
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    (F.coord i).comp (measurable_pi_apply i)
  have he : f ∘ C.project s = D.project s ∘ F.φ := funext fun x => funext fun i => F.square i x
  refine ⟨f, ⟨hf, ?_⟩, fun x => funext fun i => F.comm i (x i)⟩
  rw [Measure.map_map hf (C.project_preserving s).measurable, he,
    ← Measure.map_map (D.project_preserving s).measurable F.preserves.measurable,
    F.preserves.map_eq]

variable [Fintype ι] [StandardBorelSpace X] [StandardBorelSpace Z]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i, CompactSpace (Y i)] [∀ i, BorelSpace (Y i)]
    [∀ i, CompactSpace (W i)] [∀ i, BorelSpace (W i)]

theorem Maps.score_le (F : Maps C D) (ht : Ergodic T μ) (s : Finset ι) :
    D.score s ≤ C.score s := by
  rw [← EReal.coe_le_coe_iff, C.ks_finite ht, D.ks_finite (F.base ht)]
  let := C.project_probability s
  let := D.project_probability s
  obtain ⟨f, hf, he⟩ := F.factor s
  exact ksEntropy_le_of_isFactorMap ⟨hf, D.system_measurable s, he.comp_eq⟩
    (C.project_ergodic ht s).toMeasurePreserving
    (D.project_ergodic (F.base ht) s).toMeasurePreserving

/-- Coordinatewise factor maps between arbitrary ergodic joinings
with the same two speed lists. Neither mixing nor independence is
assumed, and the positive and negative lists may be ordered differently. -/
theorem Maps.compare (F : Maps C D) (ht : Ergodic T μ) (s : Finset ι) :
    Comparison (μ.map (C.project s)) (ν.map (D.project s)) a b C.score D.score s := by
  have hu := F.base ht
  exact comparison (fun i => (C.bound i).pos) (fun i => (C.bound i).inv_pos)
    (F.score_le ht) ((C.score_empty ht).trans (D.score_empty hu).symm)
    (D.score_mono hu) (C.subjoining_exact ht s) (D.subjoining_exact hu s)

end Coordinates
end
end InvariantGraphs.Bowen
