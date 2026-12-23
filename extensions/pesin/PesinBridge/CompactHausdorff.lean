module

public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of Hausdorff measure along compact fibers

At a fixed scale use open covers. Their costs give an upper
semicontinuous function of the parameter since the fibers form a closed
relation with compact second factor. A slight thickening of each member
of an arbitrary cover recovers the Hausdorff measure in the limit.
The argument does not assume sigma finiteness of the ambient measure.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace InvariantGraphs

variable {X Y : Type*} [EMetricSpace X] {d : ℝ} {r : ℝ≥0∞}

/-- Content computed using only open covers at a prescribed scale. -/
private noncomputable def openContent (d : ℝ) (r : ℝ≥0∞) (s : Set X) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Set X) (_ : s ⊆ ⋃ n, u n) (_ : ∀ n, IsOpen (u n) ∧ ediam (u n) ≤ r),
    ∑' n, ediam (u n) ^ d

/-- Thicken one set with any prescribed positive allowance for the cost. -/
private theorem exists_open_enlargement {s : Set X} (hd : 0 < d) (hs : ediam s < r)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ u : Set X, s ⊆ u ∧ IsOpen u ∧ ediam u ≤ r ∧ ediam u ^ d ≤ ediam s ^ d + δ := by
  let g (ε : ℝ≥0) : ℝ≥0∞ := ediam s + (ε + (ε : ℝ≥0∞))
  have hg : Continuous g := continuous_const.add (ENNReal.continuous_coe.add ENNReal.continuous_coe)
  have hg0 : g 0 = ediam s := by simp [g]
  have hpow : Continuous (fun ε => g ε ^ d) := ENNReal.continuous_rpow_const.comp hg
  have ha : ∀ᶠ ε in 𝓝 0, g ε < r :=
    (hg.tendsto 0).eventually (gt_mem_nhds (hg0.trans_lt hs))
  have hb : ∀ᶠ ε in 𝓝 0, g ε ^ d < ediam s ^ d + δ := by
    refine (hpow.tendsto 0).eventually (gt_mem_nhds ?_)
    rw [hg0]
    exact ENNReal.lt_add_right (ENNReal.rpow_ne_top_of_nonneg hd.le (ne_top_of_lt hs)) hδ.ne'
  obtain ⟨ε, hε, ha', hb'⟩ :=
    ((show ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      ((ha.and hb).filter_mono nhdsWithin_le_nhds)).exists
  have he : ediam (thickening ε s) ≤ g ε := by
    simpa only [two_mul, g] using ediam_thickening_le (s := s) ε
  exact ⟨_, self_subset_thickening (NNReal.coe_pos.mpr hε) s, isOpen_thickening,
    he.trans ha'.le, (ENNReal.rpow_le_rpow he hd.le).trans hb'.le⟩

section Content

variable [MeasurableSpace X] [BorelSpace X]

private theorem openContent_le (hd : 0 < d) (hr : 0 < r) (s : Set X) :
    openContent d r s ≤ μH[d] s := by
  obtain ⟨r', hr', hrr⟩ := exists_between hr
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le r' hr' ?_
  refine le_iInf fun t => le_iInf fun hcov => le_iInf fun hdiam => ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨ε, hε, hsum⟩ :=
    ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_pos.mpr hδ).ne' ℕ
  choose u htu ho hu hcost using fun n =>
    exists_open_enlargement hd ((hdiam n).trans_lt hrr) (hε n)
  unfold openContent
  refine iInf₂_le_of_le u (hcov.trans (iUnion_mono htu)) ?_
  refine iInf_le_of_le (fun n => ⟨ho n, hu n⟩) ?_
  have he (n : ℕ) : (⨆ _ : (t n).Nonempty, ediam (t n) ^ d) = ediam (t n) ^ d := by
    rcases (t n).eq_empty_or_nonempty with ht | ht
    · simp [ht, ENNReal.zero_rpow_of_pos hd]
    · exact iSup_pos ht
  simp_rw [he]
  refine (tsum_le_tsum hcost).trans ?_
  rw [tsum_add]
  exact add_le_add le_rfl hsum.le

private theorem hausdorff_eq_iSup_openContent (hd : 0 < d) (s : Set X) :
    μH[d] s = ⨆ n : ℕ, openContent d (n : ℝ≥0∞)⁻¹ s := by
  refine le_antisymm ?_ (iSup_le fun n =>
    openContent_le hd (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)) s)
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun r hr => ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr.ne'
  refine le_iSup_of_le n ?_
  unfold openContent
  refine le_iInf fun t => le_iInf fun hcov => le_iInf fun hdiam => ?_
  refine iInf₂_le_of_le t hcov ?_
  refine iInf_le_of_le (fun i => (hdiam i).2.trans hn.le) ?_
  exact tsum_le_tsum fun i => iSup_le fun _ => le_rfl

end Content

variable [CompactSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {S : Set (Y × X)}

private theorem measurable_openContent (hS : IsClosed S) (d : ℝ) (r : ℝ≥0∞) :
    Measurable (fun y : Y => openContent d r {x | (y, x) ∈ S}) := by
  refine measurable_of_Iio fun b => IsOpen.measurableSet ?_
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  simp only [mem_preimage, mem_Iio, openContent, iInf_lt_iff] at hy
  obtain ⟨u, hcov, hu, hb⟩ := hy
  have ho : IsOpen (⋃ n, u n) := isOpen_iUnion fun n => (hu n).1
  have hc := isClosedMap_fst_of_compactSpace _
    (hS.inter (ho.isClosed_compl.preimage continuous_snd))
  have hmem : y ∈ (Prod.fst '' (S ∩ Prod.snd ⁻¹' (⋃ n, u n)ᶜ))ᶜ := by
    rintro ⟨⟨z, x⟩, ⟨hx, hnot⟩, rfl⟩
    exact hnot (hcov hx)
  filter_upwards [hc.isOpen_compl.mem_nhds hmem] with z hz
  simp only [mem_preimage, mem_Iio, openContent, iInf_lt_iff]
  refine ⟨u, ?_, hu, hb⟩
  intro x hx
  by_contra hn
  exact hz ⟨(z, x), ⟨hx, hn⟩, rfl⟩

/-- The Hausdorff mass of a closed fiber varies measurably in its parameter.
No countability assumption on the parameter space is necessary. -/
theorem measurable_hausdorff_fiber [MeasurableSpace X] [BorelSpace X]
    (hS : IsClosed S) (hd : 0 < d) :
    Measurable (fun y : Y => (μH[d] : Measure X) {x | (y, x) ∈ S}) := by
  simp_rw [hausdorff_eq_iSup_openContent hd]
  exact Measurable.iSup fun n => measurable_openContent hS d (n : ℝ≥0∞)⁻¹

end InvariantGraphs
