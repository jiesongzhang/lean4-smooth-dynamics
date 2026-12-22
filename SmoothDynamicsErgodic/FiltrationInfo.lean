/-
Copyright (c) 2026 Marcel Morgenstern and Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern, Smooth Dynamics contributors
-/
module

public import ErgodicTheory.Krieger.SMB.Pointwise
public import SmoothDynamics.ConditionalTower
public import Mathlib.Probability.Martingale.Convergence

/-!
# Finite observations conditioned on arbitrary increasing information

We use the Lévy upward theorem and adapt the first-passage argument of
Marcel Morgenstern's `ErgodicTheory.Krieger.SMB.ChungMaker` to a general filtration.
The reconstruction formula for kernels gives the stopping estimate in extended
nonnegative reals. Convergence supplies the almost sure boundedness needed to
use a real supremum directly. The tail integral bound is imported from
`ErgodicTheory.Krieger.SMB.Pointwise`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open ErgodicTheory.Entropy ErgodicTheory.Krieger
open scoped ENNReal

namespace SmoothDynamicsErgodic

variable {X I : Type} {A : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- If the conditional probability of a cell ever drops below `u`, that
event captures at most `u` mass of the cell. -/
theorem filtration_crossing (F : Filtration ℕ mX) {s : Set X} (hs : MeasurableSet s)
    (u : ℝ≥0∞) :
    μ (s ∩ {x | ∃ n, condExpKernel μ (F n) x s < u}) ≤ u := by
  classical
  let B (k : ℕ) := {x | condExpKernel μ (F k) x s < u}
  let E (k : ℕ) := B k ∩ (⋃ j < k, B j)ᶜ
  have hB (k : ℕ) : MeasurableSet[F k] (B k) :=
    measurableSet_lt (measurable_condExpKernel hs) measurable_const
  have hE (k : ℕ) : MeasurableSet[F k] (E k) :=
    (hB k).inter (MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun hj : j < k => F.mono hj.le _ (hB j)).compl
  have he (k : ℕ) : MeasurableSet (E k) := F.le k _ (hE k)
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro k j hkj
    apply Set.disjoint_left.mpr
    rintro x ⟨hk, hk'⟩ ⟨hj, hj'⟩
    rcases lt_or_gt_of_ne hkj with h | h
    · exact hj' (mem_iUnion₂.mpr ⟨k, h, hk⟩)
    · exact hk' (mem_iUnion₂.mpr ⟨j, h, hj⟩)
  have step (k : ℕ) : μ (s ∩ E k) ≤ u * μ (E k) := by
    rw [← Measure.restrict_apply hs,
      ← SmoothDynamics.ConditionalTower.comp_restrict_trim (F.le k) (hE k),
      Measure.bind_apply hs (condExpKernel μ (F k)).aemeasurable]
    refine (setLIntegral_mono' (g := fun _ => u) (hE k) fun _ hx => hx.1.le).trans ?_
    rw [setLIntegral_const, trim_measurableSet_eq (F.le k) (hE k)]
  calc
    _ ≤ μ (s ∩ ⋃ k, E k) := by
      refine measure_mono (inter_subset_inter_right _ ?_)
      intro x hx
      change ∃ k, x ∈ B k at hx
      refine mem_iUnion.mpr ⟨Nat.find hx, Nat.find_spec hx, ?_⟩
      intro hy
      obtain ⟨j, hj, hm⟩ := mem_iUnion₂.mp hy
      exact Nat.find_min hx hj hm
    _ ≤ ∑' k, μ (s ∩ E k) := by rw [inter_iUnion]; exact measure_iUnion_le _
    _ ≤ ∑' k, u * μ (E k) := tsum_le_tsum step
    _ ≤ u := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion hd he]
      exact mul_le_of_le_one_right' (prob_le_one)

/-- Conditional probabilities converge to the conditional probability
given the limiting σ-algebra. -/
theorem filtration_cell (F : Filtration ℕ mX) {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (condExpKernel μ (F n) x).real s) atTop
      (𝓝 ((condExpKernel μ (⨆ n, F n) x).real s)) := by
  have hlevy := tendsto_ae_condExp (μ := μ) (ℱ := F) (s.indicator (fun _ => (1 : ℝ)))
  have hprob := ae_all_iff.mpr fun n =>
    condExpKernel_ae_eq_condExp (μ := μ) (F.le n) hs
  filter_upwards [hlevy, hprob, condExpKernel_ae_eq_condExp
      (μ := μ) (iSup_le F.le) hs] with x hx hn hlim
  rw [hlim]
  exact hx.congr fun n => (hn n).symm

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] {p : X → I}

def symbolPartition (μ : Measure X) (hp : Measurable p) : MeasurePartition μ I where
    cells := fun i => {y | p y = i}
    measurable := fun i => hp (measurableSet_singleton i)
    aedisjoint := by
      intro i j hij
      exact Set.disjoint_left.mpr (fun x hi hj => hij (Eq.trans (Eq.symm hi) hj)) |>.aedisjoint
    cover := eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨p x, rfl⟩

/-- Information expressed through the realised cell. -/
theorem symbol_info (hp : Measurable p) :
    (fun x => -Real.log ((condExpKernel μ A x).real {y | p y = p x})) =
      condInfoFun (𝒜 := A) (symbolPartition μ hp) := by
    classical
    let P := symbolPartition μ hp
    change _ = condInfoFun (𝒜 := A) P
    funext x
    unfold condInfoFun
    rw [Finset.sum_eq_single (p x)]
    · rw [indicator_of_mem (show x ∈ P.cells (p x) from rfl)]
      rfl
    · intro j _ hj
      exact indicator_of_notMem (show x ∉ P.cells j from fun h => hj (Eq.symm h)) _
    · simp


omit [Fintype I] in
/-- The information of a finite symbol along an increasing sequence of
σ-algebras has a pointwise limit and an integrable common majorant. -/
theorem filtration_info [Finite I] (hp : Measurable p) (A : ℕ → MeasurableSpace X)
    (hm : Monotone A) (hle : ∀ n, A n ≤ mX) :
    (∀ᵐ x ∂μ, Tendsto (fun n => -Real.log ((condExpKernel μ (A n) x).real {y | p y = p x}))
      atTop (𝓝 (-Real.log ((condExpKernel μ (⨆ n, A n) x).real {y | p y = p x})))) ∧
    ∃ g : X → ℝ, Integrable g μ ∧ ∀ᵐ x ∂μ, ∀ n,
      |(-Real.log ((condExpKernel μ (A n) x).real {y | p y = p x}))| ≤ g x := by
  classical
  let := Fintype.ofFinite I
  let F : Filtration ℕ mX := ⟨A, hm, hle⟩
  let P := symbolPartition μ hp
  let f (n : ℕ) (x : X) := -Real.log ((condExpKernel μ (A n) x).real (P.cells (p x)))
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop
      (𝓝 (-Real.log ((condExpKernel μ (⨆ n, A n) x).real (P.cells (p x))))) := by
    have hcell := ae_all_iff.mpr fun i => filtration_cell (μ := μ) F (P.measurable i)
    have hpos := ae_all_iff.mpr fun i =>
      SmoothDynamics.ConditionalPlaques.ae_pos_on_set (μ := μ) (iSup_le hle) (P.measurable i)
    filter_upwards [hcell, hpos] with x hx hp'
    have he := ENNReal.toReal_pos (hp' (p x) rfl).ne' (measure_ne_top _ _)
    exact ((hx (p x)).log he.ne').neg
  refine ⟨hconv, ?_⟩
  let g (x : X) := ⨆ n, f n x
  have hnonneg (n : ℕ) (x : X) : 0 ≤ f n x :=
    neg_nonneg.mpr (Real.log_nonpos (measureReal_nonneg) measureReal_le_one)
  have hbound : ∀ᵐ x ∂μ, ∀ n, |f n x| ≤ g x := by
    filter_upwards [hconv] with x hx n
    rw [abs_of_nonneg (hnonneg n x)]
    exact le_ciSup hx.bddAbove_range n
  refine ⟨g, ?_, hbound⟩
  have hg : Measurable g :=
    Measurable.iSup fun n => by
      change Measurable (fun x => -Real.log ((condExpKernel μ (A n) x).real {y | p y = p x}))
      rw [symbol_info hp]
      exact measurable_condInfoFun (hle n) P
  have hgn : 0 ≤ᵐ[μ] g := hbound.mono fun x hx => (abs_nonneg _).trans (hx 0)
  refine ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hgn).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt μ hgn hg.aemeasurable]
  refine lt_of_le_of_lt (le_trans ?_ (lintegral_tail_sum_le P))
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩)
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  have hcover : {x | t < g x} ⊆ ⋃ i, P.cells i ∩ {x | t < g x} :=
    fun x hx => mem_iUnion.mpr ⟨p x, rfl, hx⟩
  refine (measure_mono hcover).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ => le_min (measure_mono inter_subset_left) ?_
  refine le_trans (measure_mono_ae ?_) (filtration_crossing (μ := μ) F (P.measurable i)
    (ENNReal.ofReal (Real.exp (-t))))
  filter_upwards [hconv] with x hx
  rintro ⟨hi, hgt⟩
  refine ⟨hi, ?_⟩
  obtain ⟨n, hn⟩ := (lt_ciSup_iff hx.bddAbove_range).mp hgt
  unfold f at hn
  change p x = i at hi
  rw [hi] at hn
  refine ⟨n, ?_⟩
  have hpos : 0 < (condExpKernel μ (A n) x).real (P.cells i) := by
    by_contra! h
    rw [le_antisymm h measureReal_nonneg, Real.log_zero, neg_zero] at hn
    exact ht'.not_gt hn
  have hlt := Real.exp_lt_exp.mpr (lt_neg.mpr hn)
  rw [Real.exp_log hpos] at hlt
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hlt

end SmoothDynamicsErgodic
