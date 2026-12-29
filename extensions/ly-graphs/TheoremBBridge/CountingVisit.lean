import TheoremBBridge.CountingObservation

/-!
# Aligning the regular patches

The two observations can contract on unrelated positive subsets. Move one
subset by a finite iterate to obtain positive overlap. A sufficiently late
return to a compact block then supplies a two-sided midpoint inequality on
a smaller patch. The iterate and the patch are fixed for all word lengths.
-/

open Filter MeasureTheory Metric Set LedrappierYoung
open SmoothDynamics.PesinBlocks
open scoped Topology NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X I : Type} [MetricSpace X] {S U : Set X} {T : X ≃ X}
    {p : X → I} {χ : ℝ} {L J : ℝ≥0}

/-- A fixed delay before entering the good set only costs a fixed factor
in the Lipschitz estimate. We use half the exponential rate for the tail. -/
theorem PrefixDecay.shift (H : PrefixDecay T S p χ) (hl : LipschitzWith L T)
    (hc : 0 < χ) (j : ℕ) : PrefixDecay T (T^[j] ⁻¹' S) p (χ/2) := by
  have ht : Tendsto (fun n : ℕ => n - j) atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop (m + j)] with n hn using by omega
  let C := max 1 ((↑L : ℝ) ^ j)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  intro ε hε
  filter_upwards [ht.eventually (H (ε/C) (div_pos hε hC)), eventually_ge_atTop j] with m hm hm'
  filter_upwards [ht.eventually hm, eventually_ge_atTop (2*j)] with n hn hn'
  intro x hx y he
  have hword : Names T p (n-j) (T^[j] x) (T^[j] y) := by
    intro i hi
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact he _ (by omega)
  have h := hn _ hx _ hword
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hm'] at h
  refine h.trans (add_le_add ?_ ?_)
  · have hl' := (hl.iterate j).dist_le_mul x y
    rw [NNReal.coe_pow] at hl'
    have hle : dist (T^[j] x) (T^[j] y) ≤ C * dist x y :=
      hl'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    refine (mul_le_mul_of_nonneg_left hle (div_pos hε hC).le).trans_eq ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  have hn₀ : (n : ℝ) ≤ 2 * ((n-j : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2*(n-j) by omega)
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hn₀ hc.le])

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [MetricSpace X] in
/-- A prescribed eventual event and a visit to a positive set hold
simultaneously on a positive part of any other positive set. -/
theorem positive_hit (ht : Ergodic T μ) (hS : 0 < μ S) (hu : MeasurableSet U)
    (hU : 0 < μ U) {P : ℕ → Prop} (hp : ∀ᶠ m in atTop, P m) :
    ∃ m, P m ∧ 0 < μ (S ∩ (T^[m] ⁻¹' U)) := by
  let V (m : ℕ) := {x | P m ∧ T^[m] x ∈ U}
  have h : ∀ᵐ x ∂μ, x ∈ S → ∃ m, x ∈ V m := by
    filter_upwards [ae_frequent_visits ht hu hU] with x hx _
    obtain ⟨m, hm, hm'⟩ := (hx.and_eventually hp).exists
    exact ⟨m, hm', hm⟩
  obtain ⟨m, hm⟩ := positive_member hS V h
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hm.ne'
  exact ⟨m, hx.2.1, hm.trans_le (measure_mono fun _ hz => ⟨hz.1, hz.2.2⟩)⟩

variable [BorelSpace X] [SecondCountableTopology X]

omit [IsProbabilityMeasure μ] in
private theorem small_patch (hS : MeasurableSet S) (hs : 0 < μ S) {n : ℕ}
    {f : ℕ → X → X} (hf : ∀ i, Continuous (f i)) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ E : Set X, E ⊆ S ∧ MeasurableSet E ∧ 0 < μ E ∧
      ∀ x ∈ E, ∀ y ∈ E, ∀ i ≤ n, dist (f i x) (f i y) ≤ r i := by
  obtain ⟨z, _, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hs.ne'
    (show ∀ᵐ x ∂μ.restrict S, x ∈ (μ.restrict S).support from Measure.support_mem_ae)
  let B := ⋂ i : Fin (n+1), f i.val ⁻¹' ball (f i.val z) (r i.val / 2)
  have ho : IsOpen B := isOpen_iInter_of_finite fun i => isOpen_ball.preimage (hf i.val)
  have hB : z ∈ B := mem_iInter.mpr fun _ => mem_ball_self (half_pos (hr _))
  have hm := (Measure.mem_support_iff_forall z).mp hz _ (ho.mem_nhds hB)
  rw [Measure.restrict_apply ho.measurableSet] at hm
  refine ⟨B ∩ S, inter_subset_right, ho.measurableSet.inter hS, hm, ?_⟩
  intro x hx y hy i hi
  have h₁ : dist (f i x) (f i z) < r i / 2 :=
    mem_ball.mp (mem_iInter.mp hx.1 ⟨i, Nat.lt_succ_of_le hi⟩)
  have h₂ : dist (f i y) (f i z) < r i / 2 :=
    mem_ball.mp (mem_iInter.mp hy.1 ⟨i, Nat.lt_succ_of_le hi⟩)
  exact (dist_triangle_right _ _ (f i z)).trans (by linarith only [h₁, h₂])

variable {A : Label X}

/-- At one large time m, the two endpoints at times ±m control the
central chord on a positive patch, by a return to the compact block. -/
theorem Direction.midpoint (H : Direction μ T A) (ht : Ergodic T μ)
    (hf : Continuous T) (hb : Continuous T.symm)
    (hS : MeasurableSet S) (hs : 0 < μ S)
    {P : ℕ → Prop} (hp : ∀ᶠ m in atTop, P m) :
    ∃ (m : ℕ) (E : Set X), P m ∧ E ⊆ S ∧ MeasurableSet E ∧ 0 < μ E ∧
      ∀ x ∈ E, ∀ z ∈ E, dist z x ≤ max (dist (T^[m] z) (T^[m] x))
        (dist (T.symm^[m] z) (T.symm^[m] x)) := by
  obtain ⟨_, _, _, _, K, r, t, a, N, _, _, _, hK, hk, hr, _, ha, _, hw, _⟩ := H
  obtain ⟨m, ⟨hm, hN⟩, hhit⟩ := positive_hit ht hs hK.measurableSet hk
    (hp.and (eventually_ge_atTop N))
  let f (i : ℕ) := T.symm^[i] ∘ T^[m]
  obtain ⟨E, hE, hEm, he, hsmall⟩ := small_patch (n := 2*m) (f := f)
    (hS.inter (ht.measurable.iterate m hK.measurableSet)) hhit
    (fun i => (hb.iterate i).comp (hf.iterate m)) (fun i => mul_pos hr (scale_pos (-t) i))
  refine ⟨m, E, hm, fun x hx => (hE hx).1, hEm, he, ?_⟩
  intro x hx z hz
  have h := hw (T^[m] x) (hE hx).2 (T^[m] z) (T^[m] x) m hN
    (hsmall x hx z hz) (hsmall x hx x hx)
  have hl : Function.LeftInverse T.symm T := T.symm_apply_apply
  rw [hl.iterate m z, hl.iterate m x, two_mul, Function.iterate_add_apply,
    Function.iterate_add_apply, hl.iterate m z, hl.iterate m x] at h
  exact h.trans (mul_le_of_le_one_left (le_max_of_le_left dist_nonneg)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) (neg_nonpos.mpr ha.le))))

end InvariantGraphs.TwoSided.Counting
