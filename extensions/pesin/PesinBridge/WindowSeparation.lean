import PesinBridge.WindowTrackingStep

/-!
# Positive entropy loss gives separated graph pairs on a positive-measure set

If two points of a base atom do not lift into the same fast leaf, tracking
precludes arbitrarily late close approaches at the observation scale.
The final uniform-time sets are projections of compact sets of pairs.
This avoids projecting a condition involving measurable partition atoms.
-/

open Filter MeasureTheory Set RenormalisationCLT.Pesin
open SmoothDynamics.ConditionalPlaques
open scoped Topology

namespace InvariantGraphs

variable {X Z B : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure X} [IsProbabilityMeasure μ] {P : MeasurablePartition X}
    {b : X → B} {f : X ≃ X} {F : Z ≃ Z} {φ : X → Z} {c τ s t : ℝ}

/-- At positive loss, the same pair of points realizes both inequalities
at every sufficiently late backward time. The starting time is uniform
over a measurable set of positive measure. -/
theorem WindowTracking.separation (ht : WindowTracking μ f F τ φ P.index c)
    (h : FastRefinement μ f F τ φ P.index b) (he : Ergodic f μ)
    (hφ : Function.Semiconj φ f F) (hm : Continuous φ) (hi : Continuous f.symm)
    (p : FastAtoms μ f t P) (hgen : NameGenerates μ f P.index) (hfin : FiniteStep μ f P.index)
    (hloss : 0 < stepRate μ f P.index - stepRate μ f b) (_hs : 0 < s) (hst : s < t) :
    ∃ N : ℕ, ∃ E : Set X, MeasurableSet E ∧ 0 < μ E ∧ ∀ x ∈ E, ∃ y, ∀ n : ℕ, N ≤ n →
      dist (f.symm^[n] x) (f.symm^[n] y) ≤ Real.exp (-s * n) ∧
      Real.exp (-c * n) ≤ dist (φ (f.symm^[n] x)) (φ (f.symm^[n] y)) := by
  let S (N : ℕ) := {z : X × X | ∀ n : ℕ, N ≤ n →
    dist (f.symm^[n] z.1) (f.symm^[n] z.2) ≤ Real.exp (-s * n) ∧
    Real.exp (-c * n) ≤ dist (φ (f.symm^[n] z.1)) (φ (f.symm^[n] z.2))}
  let E (N : ℕ) := Prod.fst '' S N
  have hclosed (N : ℕ) : IsClosed (S N) := by
    unfold S
    rw [ofPred_forall]
    refine isClosed_iInter fun n => ?_
    rw [ofPred_forall]
    refine isClosed_iInter fun _ => ?_
    have hx : Continuous (fun z : X × X => f.symm^[n] z.1) :=
      (hi.iterate n).comp continuous_fst
    have hy : Continuous (fun z : X × X => f.symm^[n] z.2) :=
      (hi.iterate n).comp continuous_snd
    exact (isClosed_le (hx.dist hy) continuous_const).inter
      (isClosed_le continuous_const ((hm.comp hx).dist (hm.comp hy)))
  suffices hpos : ∃ N, 0 < μ (E N) by
    obtain ⟨N, hN⟩ := hpos
    refine ⟨N, E N, ((hclosed N).isCompact.image continuous_fst).isClosed.measurableSet,
      hN, ?_⟩
    rintro _ ⟨⟨x,y⟩, hxy, rfl⟩
    exact ⟨y, hxy⟩
  by_contra hnull
  have havoid : ∀ᵐ x ∂μ, ∀ N, x ∉ E N := by
    refine ae_all_iff.mpr fun N => ?_
    have hz : μ (E N) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp (fun h => hnull ⟨N, h⟩))
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hz
  obtain ⟨G, U, _, hU, htrack⟩ := ht
  have heq := (h.conditional_invariance he.toMeasurePreserving hφ P.measurable_index
    p.increasing hgen hfin).2.2.2
  apply (sub_pos.mp hloss).ne
  apply heq.mpr
  filter_upwards [havoid, hU, p.outer, ae_same_label (μ := μ) P.measurable_index]
    with x hx hxU houter hlabel
  filter_upwards [hlabel] with y hy
  by_contra hleaf
  have hfar : ∀ᶠ n : ℕ in atTop, Real.exp (-c * n) ≤
      dist (φ (f.symm^[n] x)) (φ (f.symm^[n] y)) := by
    by_contra hnear
    obtain ⟨j, hj, hclose⟩ := extraction_forall_of_frequently (fun _ => not_eventually.mp hnear)
    apply hleaf
    refine htrack (G x) (fun _ => x) (fun _ => y) j x y hj.tendsto_atTop
      tendsto_const_nhds tendsto_const_nhds (fun n => ⟨hxU, le_rfl, hy.symm, ?_⟩)
    exact (lt_of_not_ge (hclose n)).le.trans
      (le_mul_of_one_le_left (Real.exp_pos _).le one_le_two)
  obtain ⟨R, hR⟩ := houter
  have hbase : ∀ᶠ n : ℕ in atTop, dist (f.symm^[n] x) (f.symm^[n] y) ≤
      Real.exp (-s * n) := by
    have hlim := Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hst))
    filter_upwards [hlim.eventually (eventually_ge_atTop R)] with n hn
    refine (hR (show y ∈ P.atom x from hy) n).trans
      ((mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq ?_)
    simp only [Function.comp_apply, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbase.and hfar)
  exact hx N ⟨(x, y), hN, rfl⟩

end InvariantGraphs
