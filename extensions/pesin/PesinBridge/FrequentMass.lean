module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recurrent blocks and a fixed family of recurrent slices

A second moment argument gives a uniform positive return mass along
arbitrarily large times. A separate dominated convergence argument
turns lower bounds for the mean of varying slice masses into
recurrence on a positive measure set of fixed slices.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace InvariantGraphs

section Returns

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem intersection_second_moment (s : ℕ → Set X)
    (hm : ∀ i, MeasurableSet (s i)) {p : ℝ} (hp : ∀ i, μ.real (s i) = p)
    (m : ℕ) :
    ((m : ℝ) * p) ^ 2 ≤
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, μ.real (s i ∩ s j) := by
  classical
  let f (i : ℕ) := (s i).indicator (1 : X → ℝ)
  let g (x : X) := ∑ i ∈ Finset.range m, f i x
  have hf (i : ℕ) : Integrable (f i) μ := (integrable_const _).indicator (hm i)
  have hg : Integrable g μ := integrable_finsetSum _ (fun i _ => hf i)
  have hmean : ∫ x, g x ∂μ = m * p := by
    unfold g
    rw [integral_finsetSum _ (fun i _ => hf i)]
    simp [f, integral_indicator_one (hm _), hp]
  let d (i j : ℕ) := (s i ∩ s j).indicator (1 : X → ℝ)
  have hd (i j : ℕ) : Integrable (d i j) μ :=
    (integrable_const _).indicator ((hm i).inter (hm j))
  have hgg : (fun x => g x ^ 2) =
      fun x => ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, d i j x := by
    funext x
    unfold g
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : x ∈ s i <;> by_cases hj : x ∈ s j <;> simp [d, f, hi, hj]
  have hs (i : ℕ) : Integrable (fun x => ∑ j ∈ Finset.range m, d i j x) μ :=
    integrable_finsetSum _ fun j _ => hd i j
  have hsq : Integrable (fun x => g x ^ 2) μ := by
    rw [hgg]
    exact integrable_finsetSum _ fun i _ => hs i
  have hval : ∫ x, g x ^ 2 ∂μ =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, μ.real (s i ∩ s j) := by
    rw [hgg, integral_finsetSum _ (fun i _ => hs i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hd i j)]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one ((hm i).inter (hm j))
  have ht : ∫ x, 2 * (m * p) * g x - (m * p)^2 ∂μ ≤ ∫ x, g x ^ 2 ∂μ :=
    integral_mono ((hg.const_mul _).sub (integrable_const _)) hsq fun x => by
      dsimp only
      nlinarith [sq_nonneg (g x - m * p)]
  rw [integral_sub (hg.const_mul _) (integrable_const _), integral_const_mul,
    hmean, integral_const, hval] at ht
  rw [show μ.real univ = 1 by simp [Measure.real_def], one_smul] at ht
  linarith only [ht]

/-- Recurrence with any fixed mass level below the independent value.
The transformation need not be ergodic or invertible. -/
theorem frequently_return_mass_gt {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hm : MeasurableSet A) {c : ℝ} (hc : 0 ≤ c) (hl : c < μ.real A ^ 2) :
    ∃ᶠ n : ℕ in atTop, c < μ.real (A ∩ T^[n] ⁻¹' A) := by
  by_contra hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp hn)
  let s (i : ℕ) := T^[i * N] ⁻¹' A
  have hmeas (i : ℕ) : MeasurableSet (s i) := hm.preimage (hT.measurable.iterate _)
  have hmass (i : ℕ) : μ.real (s i) = μ.real A :=
    (hT.iterate _).measureReal_preimage hm.nullMeasurableSet
  have hoff (i j : ℕ) (hij : i < j) : μ.real (s i ∩ s j) ≤ c := by
    let n := (j - i) * N
    have he : s i ∩ s j = T^[i*N] ⁻¹' (A ∩ T^[n] ⁻¹' A) := by
      have hj : j*N = n + i*N := by rw [← add_mul, Nat.sub_add_cancel hij.le]
      unfold s
      rw [hj, Function.iterate_add, preimage_inter, preimage_comp]
    rw [he, (hT.iterate _).measureReal_preimage
      (hm.inter (hm.preimage (hT.measurable.iterate n))).nullMeasurableSet]
    exact le_of_not_gt (hN n (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hij)))
  have hrow (m i : ℕ) (hi : i ∈ Finset.range m) :
      ∑ j ∈ Finset.range m, μ.real (s i ∩ s j) ≤ m * c + 1 := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (c + if i = j then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with h
        · have hu : μ.real univ = 1 := by simp [Measure.real_def]
          exact (measureReal_mono (subset_univ _)).trans
            (hu.le.trans (le_add_of_nonneg_left hc))
        · rw [add_zero]
          rcases lt_or_gt_of_ne h with hlt | hgt
          · exact hoff i j hlt
          · rw [inter_comm]; exact hoff j i hgt
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hi]
  obtain ⟨m, hbig⟩ := exists_nat_gt (1 / (μ.real A ^ 2 - c))
  have hm0 : (0 : ℝ) < m := (one_div_pos.mpr (sub_pos.mpr hl)).trans hbig
  have hsum := (intersection_second_moment s hmeas hmass m).trans
    (Finset.sum_le_sum (fun i hi => hrow m i hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hlower := (div_lt_iff₀ (sub_pos.mpr hl)).mp hbig
  linarith only [hsum, mul_lt_mul_of_pos_left hlower hm0]

theorem frequently_return_mass {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hm : MeasurableSet A) (hp : 0 < μ A) :
    ∃ᶠ n : ℕ in atTop, μ.real A ^ 2 / 2 ≤ μ.real (A ∩ T^[n] ⁻¹' A) := by
  have hpos : 0 < μ.real A := ENNReal.toReal_pos hp.ne' (measure_ne_top μ A)
  exact (frequently_return_mass_gt hT hm (half_pos (sq_pos_of_pos hpos)).le
    (half_lt_self (sq_pos_of_pos hpos))).mono (fun _ h => h.le)

end Returns

section Slices

variable {U : Type*} [MeasurableSpace U] {ν : Measure U} [IsFiniteMeasure ν]

/-- A positive mean at arbitrarily large times implies a positive measure
set of fixed parameters with infinitely many large values. -/
theorem positive_frequent_mass {g : ℕ → U → ℝ} (hm : ∀ n, Measurable (g n))
    (hn : ∀ n u, 0 ≤ g n u) (hb : ∀ n u, g n u ≤ 1) {c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ n : ℕ in atTop, c ≤ ∫ u, g n u ∂ν) :
    ∃ d : ℝ, 0 < d ∧ 0 < ν {u | ∃ᶠ n : ℕ in atTop, d ≤ g n u} := by
  let d := c / (ν.real univ + 1)
  have hd : 0 < d := div_pos hc (add_pos_of_nonneg_of_pos measureReal_nonneg one_pos)
  have hd' : ν.real univ * d < c := by
    have he : d * (ν.real univ + 1) = c := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨d, hd, ?_⟩
  by_contra! hz
  have hae : ∀ᵐ u ∂ν, ¬ ∃ᶠ n : ℕ in atTop, d ≤ g n u := by
    rw [ae_iff]
    simp only [not_not]
    exact nonpos_iff_eq_zero.mp hz
  let f (n : ℕ) (u : U) := max d (g n u)
  have hm' (n : ℕ) : AEStronglyMeasurable (f n) ν :=
    (measurable_const.max (hm n)).aestronglyMeasurable
  have hb' (n : ℕ) : ∀ᵐ u ∂ν, ‖f n u‖ ≤ max d 1 := by
    refine ae_of_all _ fun u => ?_
    rw [Real.norm_of_nonneg (hd.le.trans (le_max_left _ _))]
    exact max_le_max le_rfl (hb n u)
  have hl : ∀ᵐ u ∂ν, Tendsto (fun n => f n u) atTop (𝓝 d) := by
    filter_upwards [hae] with u hu
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [not_frequently.mp hu] with n hn'
    exact (max_eq_left (not_le.mp hn').le).symm
  have hlim := tendsto_integral_of_dominated_convergence
    (fun _ => max d 1) hm' (integrable_const _) hb' hl
  rw [integral_const, smul_eq_mul] at hlim
  obtain ⟨n, hgn, hfn⟩ := (h.and_eventually (hlim.eventually_lt_const hd')).exists
  have hg : Integrable (g n) ν := Integrable.of_bound (hm n).aestronglyMeasurable 1
    (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (hn n u)]; exact hb n u)
  exact (not_lt.mpr (hgn.trans (integral_mono hg
    (Integrable.of_bound (hm' n) _ (hb' n)) (fun _ => le_max_right _ _)))) hfn

end Slices

end InvariantGraphs
