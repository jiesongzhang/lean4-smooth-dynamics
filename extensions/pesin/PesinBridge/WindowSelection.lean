module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Selecting one iterate and a measurable expansion rate

At a typical center each sufficiently long iterate satisfies a local
alternative. Two increasing unions yield one positive time and one common
pair of constants on a set of large measure. On its complement the global
Lipschitz constant gives a deterministic rate. No measurability of the
original point-dependent neighborhood or constant is needed.
-/

@[expose] public section

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal

namespace InvariantGraphs

variable {X Z : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem window_large_block {B : ℕ → ℕ → Set X} (hmono : ∀ m, Monotone (B m))
    (h : ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, ∃ n, x ∈ B m n) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ n : ℕ, 1 - ε < μ.real (B m n) := by
  let D := fun N : ℕ => ⋂ m ≥ N, ⋃ n, B m n
  have hD : Monotone D := by
    intro i j hij x hx
    exact mem_iInter₂.mpr fun m hm => mem_iInter₂.mp hx m (hij.trans hm)
  have hfull : μ (⋃ N, D N) = 1 := by
    refine le_antisymm (prob_le_one) ?_
    rw [show (1 : ℝ≥0∞) = μ univ by simp]
    apply measure_mono_ae
    filter_upwards [h] with x hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp hx
    exact fun _ => mem_iUnion_of_mem N (mem_iInter₂.mpr fun m hm => mem_iUnion.mpr (hN m hm))
  have ht : Tendsto (fun m => μ.real (D m)) atTop (𝓝 1) := by
    have hd := tendsto_measure_iUnion_atTop (μ := μ) hD
    rw [hfull] at hd
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hd
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually_const_lt (sub_lt_self _ he))).exists
  have hu : 1 - ε < μ.real (⋃ n, B m n) :=
    hm'.trans_le (measureReal_mono fun _ hx => mem_iInter₂.mp hx m le_rfl)
  have hu' : Tendsto (fun n => μ.real (B m n)) atTop (𝓝 (μ.real (⋃ n, B m n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (hmono m))
  exact ⟨m, hm, (hu'.eventually_const_lt hu).exists⟩

variable [MetricSpace X] [BorelSpace X] [MetricSpace Z]
    {f : X ≃ X} {F : Z → Z} {φ : X → Z} {K : ℝ≥0} {r u : ℝ}

set_option maxHeartbeats 600000 in
/-- Also applies to negative target rates. The given rate remains a pointwise
lower bound, so an auxiliary distance decaying at that rate can be included. -/
theorem window_selection_signed {W : Type*} [MetricSpace W] {q : X → W}
    (hq : Continuous q) (hφ : Continuous φ) (hsem : Function.Semiconj φ f F)
    (hF : LipschitzWith K F) (hru : r < u)
    (hloc : ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ Real.exp ((m : ℝ) * r) * dist (φ x) (φ y) ∨
      dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ C * dist (q x) (q y)) :
    ∃ m : ℕ, 0 < m ∧ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ A : X → ℝ, Measurable A ∧
      Integrable A μ ∧ (∫ x, A x ∂μ) < u ∧ (∀ x, r ≤ A x) ∧ ∀ x y, dist x y < δ →
      dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ Real.exp ((m : ℝ) * A x) * dist (φ x) (φ y) ∨
      dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ C * dist (q x) (q y) := by
  let C := fun n : ℕ => (n : ℝ) + 1
  let δ := fun n => 1 / C n
  have hc (n) : 0 < C n := by unfold C; positivity
  have hc' : Monotone C := fun i j hij => add_le_add_left (Nat.cast_le.mpr hij) _
  have hδ : Antitone δ :=
    fun i j hij => one_div_le_one_div_of_le (hc i) (hc' hij)
  let B := fun m n : ℕ => {x | ∀ y, δ n ≤ dist x y ∨
    dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ Real.exp ((m : ℝ) * r) * dist (φ x) (φ y) ∨
    dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ C n * dist (q x) (q y)}
  have hB (m n : ℕ) : MeasurableSet (B m n) := by
    have ht : Continuous fun x => φ (f^[m] x) := by
      simp_rw [hsem.iterate_right m _]
      exact (hF.continuous.iterate m).comp hφ
    apply IsClosed.measurableSet
    unfold B
    rw [ofPred_forall]
    exact isClosed_iInter fun y =>
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).union
        ((isClosed_le (ht.dist continuous_const) (continuous_const.mul
          (hφ.dist continuous_const))).union (isClosed_le (ht.dist continuous_const)
            (continuous_const.mul (hq.dist continuous_const))))
  have hmono (m) : Monotone (B m) := by
    intro i j hij x hx y
    rcases hx y with hxy | hxy | hxy
    · exact .inl ((hδ hij).trans hxy)
    · exact .inr (.inl hxy)
    · exact .inr (.inr (hxy.trans (mul_le_mul_of_nonneg_right (hc' hij) dist_nonneg)))
  have hlarge : ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, ∃ n, x ∈ B m n := by
    filter_upwards [hloc] with x hx
    filter_upwards [hx] with m hm
    obtain ⟨L, _, hL⟩ := hm
    obtain ⟨η, hη, hs⟩ := Metric.mem_nhds_iff.mp hL
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hη
    let n := max i ⌈L⌉₊
    have h1 : δ n < η := (hδ (le_max_left _ _)).trans_lt hi
    have h2 : L ≤ C n := (Nat.le_ceil L).trans
      ((Nat.cast_le.mpr (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one))
    refine ⟨n, fun y => ?_⟩
    rcases le_or_gt (δ n) (dist x y) with hl | hl
    · exact .inl hl
    have hy : y ∈ ball x η := mem_ball.mpr (by rw [dist_comm]; exact hl.trans h1)
    exact .inr ((hs hy).imp_right fun he =>
      he.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg))
  let L := Real.log ((K : ℝ) + 2) + |r|
  have hL : 0 < L := add_pos_of_pos_of_nonneg
    (Real.log_pos (by linarith only [K.coe_nonneg])) (abs_nonneg _)
  obtain ⟨m, hm, n, hn⟩ := window_large_block hmono hlarge (div_pos (sub_pos.mpr hru) hL)
  let g := (B m n)ᶜ.indicator (fun _ => L)
  have hg : Integrable g μ := (integrable_const L).indicator (hB m n).compl
  refine ⟨m, hm, C n, δ n, hc n, one_div_pos.mpr (hc n), fun x => r + g x,
    measurable_const.add (measurable_const.indicator (hB m n).compl),
    (integrable_const r).add hg, ?_, ?_, ?_⟩
  · rw [integral_add (integrable_const r) hg, integral_const]
    unfold g
    rw [integral_indicator (hB m n).compl, setIntegral_const, measureReal_compl (hB m n),
      probReal_univ, one_smul, smul_eq_mul]
    have hb : (1 - μ.real (B m n)) * L < u - r :=
      (lt_div_iff₀ hL).mp (by linarith only [hn])
    linarith only [hb]
  · exact fun x => le_add_of_nonneg_right
      (indicator_nonneg (fun _ _ => hL.le) x)
  intro x y hxy
  dsimp only
  by_cases hx : x ∈ B m n
  · have he : g x = 0 := indicator_of_notMem (notMem_compl_iff.mpr hx) _
    rw [he, add_zero]
    exact (hx y).resolve_left hxy.not_ge
  · left
    have he : g x = L := indicator_of_mem hx _
    have hK : (K : ℝ) ≤ Real.exp (r + L) := by
      refine le_trans (b := Real.exp (Real.log ((K : ℝ) + 2))) ?_
        (Real.exp_le_exp.mpr (by unfold L; linarith only [neg_le_abs r]))
      rw [Real.exp_log (by positivity)]
      exact le_add_of_nonneg_right (by norm_num)
    rw [he, hsem.iterate_right m x, hsem.iterate_right m y, Real.exp_nat_mul]
    refine ((hF.iterate m).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ K.coe_nonneg hK _) dist_nonneg

/-- Uniformize a local two-term estimate, allowing a rate with small mean
in place of the fixed rate on the exceptional set. -/
theorem window_selection (hφ : Continuous φ) (hsem : Function.Semiconj φ f F)
    (hF : LipschitzWith K F) (hr : 0 < r) (hru : r < u)
    (hloc : ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ Real.exp ((m : ℝ) * r) * dist (φ x) (φ y) ∨
      dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ C * dist x y) :
    ∃ m : ℕ, 0 < m ∧ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ A : X → ℝ, Measurable A ∧
      Integrable A μ ∧ (∫ x, A x ∂μ) < u ∧ ∀ x y, dist x y < δ →
      dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ Real.exp ((m : ℝ) * A x) * dist (φ x) (φ y) ∨
      dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ C * dist x y := by
  have _ := hr
  obtain ⟨m, hm, C, δ, hC, hδ, A, hA, hi, hu, _, hs⟩ :=
    window_selection_signed continuous_id hφ hsem hF hru hloc
  exact ⟨m, hm, C, δ, hC, hδ, A, hA, hi, hu, hs⟩

end InvariantGraphs
