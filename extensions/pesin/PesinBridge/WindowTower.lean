import PesinBridge.EntropyRigidity

/-!
# Multiplying conditional estimates on a set

On each atom in the window we may bound a weight, on the test set alone,
by a function of the next label whose conditional integral is at most one.
The majorant may be chosen anew at each atom. No measurable selection of
majorants is needed. Backward induction bounds the weighted test mass by
the mass of any set containing its initial cylinders.
-/

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped ENNReal
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower

namespace InvariantGraphs

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [MeasurableEq Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {S T : Set X}
    {A : ℕ → X → Y} {w : ℕ → X → ℝ≥0∞} {m n : ℕ}

private theorem ae_one_step {a b : X → Y} {v V : X → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hi : mY.comap a ≤ mY.comap b)
    (hm : Measurable (S.indicator V))
    (hV : ∀ᵐ x ∂μ, (∫⁻ y, S.indicator V y ∂law μ b x) ≤ 1)
    (hu : ∀ᵐ x ∂μ, ∃ u : Y → ℝ≥0∞,
      (∀ y ∈ S, a y = a x → v y ≤ u (b y)) ∧
      (∫⁻ y, u (b y) ∂law μ a x) ≤ 1) :
    ∀ᵐ x ∂μ, (∫⁻ y, S.indicator (fun z => v z * V z) y ∂law μ a x) ≤ 1 := by
  have hk := (condExpKernel μ (mY.comap b)).measurable.mono hb.comap_le le_rfl
  have hh : ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ b x, a y = a x ∧ b y = b x :=
    (ae_same_observation (μ := μ) hb.comap_le (measurable_iff_comap_le.mpr hi)).and
      (ae_same_label (μ := μ) hb) |>.mono fun _ h => h.1.and h.2
  filter_upwards [hu, ae_bind_condExpKernel (μ := μ) hi hb.comap_le,
    ae_ae_condExpKernel ha.comap_le (hh.and hV), ae_same_label (μ := μ) ha]
    with x hx ht hq hs
  obtain ⟨u, hub, hui⟩ := hx
  change (law μ a x).bind (law μ b) = law μ a x at ht
  refine le_trans ?_ hui
  conv_lhs => rw [← ht]
  refine le_trans (Measure.lintegral_bind_le _ _ hk.aemeasurable) ?_
  apply lintegral_mono_ae
  filter_upwards [hq, hs] with y hy hy'
  refine le_trans (b := ∫⁻ z, u (b y) * S.indicator V z ∂law μ b y) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [hy.1] with z hz
    by_cases h : z ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h]
      exact mul_le_mul_left (by rw [← hz.2]; exact hub z h (hz.1.trans hy')) _
    · simp [h]
  · rw [lintegral_const_mul _ hm]
    exact (mul_le_mul_right hy.2 _).trans (mul_one _).le

private theorem ae_window_bound (hS : MeasurableSet S)
    (ha : ∀ j, Measurable (A j))
    (hi : ∀ j, mY.comap (A j) ≤ mY.comap (A (j+1)))
    (hw : ∀ j, Measurable (w j))
    (hmn : m ≤ n)
    (hu : ∀ j, m ≤ j → j < n → ∀ᵐ x ∂μ, ∃ u : Y → ℝ≥0∞,
      (∀ y ∈ S, A j y = A j x → w j y ≤ u (A (j+1) y)) ∧
      (∫⁻ y, u (A (j+1) y) ∂law μ (A j) x) ≤ 1) :
    ∀ᵐ x ∂μ, (∫⁻ y, S.indicator
      (fun z => ∏ j ∈ Finset.Ico m n, w j z) y ∂law μ (A m) x) ≤ 1 := by
  induction hmn using Nat.decreasingInduction with
  | self =>
    filter_upwards with x
    simp [lintegral_indicator hS, prob_le_one]
  | of_succ j hj ih =>
    have hp (z : X) : ∏ i ∈ Finset.Ico j n, w i z =
        w j z * ∏ i ∈ Finset.Ico (j+1) n, w i z := by
      rw [← Finset.prod_Ico_consecutive _ (Nat.le_succ j) hj]
      simp
    simp_rw [hp]
    exact ae_one_step (ha j) (ha (j+1)) (hi j)
      ((Finset.measurable_prod _ (fun i _ => hw i)).indicator hS)
      (ih fun i h => hu i (by omega)) (hu j le_rfl hj)

/-- A mass bound in terms of the weights on a window. -/
theorem window_mass_le (hS : MeasurableSet S) (hT : MeasurableSet T)
    (ha : ∀ j, Measurable (A j))
    (hi : ∀ j, mY.comap (A j) ≤ mY.comap (A (j+1)))
    (hw : ∀ j, Measurable (w j))
    (hmn : m ≤ n)
    (hu : ∀ j, m ≤ j → j < n → ∀ᵐ x ∂μ, ∃ u : Y → ℝ≥0∞,
      (∀ y ∈ S, A j y = A j x → w j y ≤ u (A (j+1) y)) ∧
      (∫⁻ y, u (A (j+1) y) ∂law μ (A j) x) ≤ 1)
    (hc : ∀ y ∈ S, ∀ x, A m x = A m y → x ∈ T)
    {L : ℝ≥0∞} (hl : ∀ y ∈ S, L ≤ ∏ j ∈ Finset.Ico m n, w j y) :
    L * μ S ≤ μ T := by
  let V (z : X) := ∏ j ∈ Finset.Ico m n, w j z
  have hk := (condExpKernel μ (mY.comap (A m))).measurable.mono (ha m).comap_le le_rfl
  calc
    _ = ∫⁻ y, S.indicator (fun _ => L) y ∂μ := by
      rw [lintegral_indicator hS, setLIntegral_const]
    _ ≤ ∫⁻ y, S.indicator V y ∂μ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ S
      · simpa [hy] using hl y hy
      · simp [hy]
    _ = ∫⁻ y, S.indicator V y ∂μ.bind (law μ (A m)) := by rw [bind_law_eq μ (ha m)]
    _ ≤ ∫⁻ x, T.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
      refine le_trans (Measure.lintegral_bind_le _ _ hk.aemeasurable) ?_
      apply lintegral_mono_ae
      filter_upwards [ae_window_bound hS ha hi hw hmn hu, ae_same_label (μ := μ) (ha m)]
        with x hx hx'
      by_cases h : x ∈ T
      · rw [indicator_of_mem h]
        exact hx
      rw [indicator_of_notMem h]
      apply le_of_eq
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hx'] with y hy
      exact indicator_of_notMem (fun hys => h (hc y hys x hy.symm)) V
    _ = μ T := by simp [lintegral_indicator hT]

end InvariantGraphs
