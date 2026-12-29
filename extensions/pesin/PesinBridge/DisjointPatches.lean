module

public import PesinBridge.CompactImageBound
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Gluing transverse volume estimates from finite families of patches

The target patches need only account for a fixed fraction of the target
mass in sum. The patches and the maps can change with the accuracy.
On the source side, multiplicity is controlled almost everywhere.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology
open scoped ENNReal ContDiff Classical

namespace InvariantGraphs

/-- Integrate the number of source patches through a point. This is the
almost-everywhere version of the covering estimate in Castro's
`RenormalisationCLT.Pesin.UnstableHolonomyCover`. -/
theorem sum_measure_le_of_ae_multiplicity {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (κ : Measure X) (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i))
    {W : Set X} (hw : ∀ i, U i ⊆ W) {m : ℕ}
    (hm : ∀ᵐ x ∂κ, {i ∈ (Finset.univ : Finset ι) | x ∈ U i}.card ≤ m) :
    ∑ i, κ (U i) ≤ (m : ℝ≥0∞) * κ W := by
  let f := fun i => (U i).indicator (fun _ => (1 : ℝ≥0∞))
  have h (i : ι) : κ (U i) = ∫⁻ x in W, f i x ∂κ := by
    unfold f
    rw [lintegral_indicator (hU i), setLIntegral_const,
      Measure.restrict_apply (hU i), inter_eq_self_of_subset_left (hw i), one_mul]
  rw [← setLIntegral_const]
  simp_rw [h]
  rw [← lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hU i))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hm] with x hx
  calc
    ∑ i, f i x = ({i ∈ (Finset.univ : Finset ι) | x ∈ U i}.card : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x ∈ U i <;> simp [f, hi]
    _ ≤ m := Nat.cast_le.mpr hx

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (κ : Measure V) [IsAddHaarMeasure κ]
    {S T : Set V} {J θ : ℝ}

/-- Quantitative comparison with an almost-everywhere multiplicity bound.
The comparison constants are uniform across shrinking neighborhoods. -/
theorem mass_le_of_ae_bounded_patches {c : ℝ≥0∞} (hS : IsCompact S) (m : ℕ)
    (hp : ∀ r > (0 : ℝ), ∃ (N : ℕ) (U : Fin N → Set V) (e : Fin N → V ≃ₜ V),
      (∀ i, IsCompact (U i)) ∧ c ≤ ∑ i, κ (U i) ∧
      (∀ i, ContDiff ℝ 1 (e i)) ∧ (∀ i, (e i).symm '' U i ⊆ thickening r S) ∧
      (∀ i, ∀ x ∈ (e i).symm '' U i, |LinearMap.det (fderiv ℝ (e i) x : V →ₗ[ℝ] V)| ≤ J) ∧
      ∀ᵐ x ∂κ, {i ∈ (Finset.univ : Finset (Fin N)) | x ∈ (e i).symm '' U i}.card ≤ m) :
    c ≤ ENNReal.ofReal J * (m : ℝ≥0∞) * κ S := by
  have hlim : Tendsto (fun r => κ (thickening r S)) (𝓝[>] 0) (𝓝 (κ S)) :=
    tendsto_measure_thickening_of_isClosed
      ⟨1, one_pos, (hS.isBounded.thickening (δ := 1)).measure_lt_top.ne⟩ hS.isClosed
  have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := J)) (ENNReal.natCast_ne_top m)
  refine ge_of_tendsto (ENNReal.Tendsto.const_mul hlim (Or.inr hf)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨N, U, e, hu, ht, he, hs, hd, hm⟩ := hp r hr
  have hv := sum_measure_le_of_ae_multiplicity κ (fun i => (e i).symm '' U i)
    (fun i => ((hu i).image (e i).symm.continuous).measurableSet) hs hm
  refine ht.trans ((Finset.sum_le_sum (fun i _ =>
    measure_le_of_pullback_det κ (hu i) (e i) (he i) (hd i))).trans ?_)
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_right hv _

theorem measure_le_of_ae_bounded_patches (hS : IsCompact S) (m : ℕ)
    (hp : ∀ r > (0 : ℝ), ∃ (N : ℕ) (U : Fin N → Set V) (e : Fin N → V ≃ₜ V),
      (∀ i, IsCompact (U i)) ∧ ENNReal.ofReal θ * κ T ≤ ∑ i, κ (U i) ∧
      (∀ i, ContDiff ℝ 1 (e i)) ∧ (∀ i, (e i).symm '' U i ⊆ thickening r S) ∧
      (∀ i, ∀ x ∈ (e i).symm '' U i, |LinearMap.det (fderiv ℝ (e i) x : V →ₗ[ℝ] V)| ≤ J) ∧
      ∀ᵐ x ∂κ, {i ∈ (Finset.univ : Finset (Fin N)) | x ∈ (e i).symm '' U i}.card ≤ m) :
    ENNReal.ofReal θ * κ T ≤ ENNReal.ofReal J * (m : ℝ≥0∞) * κ S :=
  mass_le_of_ae_bounded_patches κ hS m hp

/-- Pointwise source multiplicity bounded by m. -/
theorem measure_le_of_bounded_patches (hS : IsCompact S) (m : ℕ)
    (hp : ∀ r > (0 : ℝ), ∃ (N : ℕ) (U : Fin N → Set V) (e : Fin N → V ≃ₜ V),
      (∀ i, IsCompact (U i)) ∧ ENNReal.ofReal θ * κ T ≤ ∑ i, κ (U i) ∧
      (∀ i, ContDiff ℝ 1 (e i)) ∧ (∀ i, (e i).symm '' U i ⊆ thickening r S) ∧
      (∀ i, ∀ x ∈ (e i).symm '' U i, |LinearMap.det (fderiv ℝ (e i) x : V →ₗ[ℝ] V)| ≤ J) ∧
      ∀ x, {i ∈ (Finset.univ : Finset (Fin N)) | x ∈ (e i).symm '' U i}.card ≤ m) :
    ENNReal.ofReal θ * κ T ≤ ENNReal.ofReal J * (m : ℝ≥0∞) * κ S := by
  apply measure_le_of_ae_bounded_patches κ hS m
  intro r hr
  obtain ⟨N, U, e, hu, ht, he, hs, hd, hm⟩ := hp r hr
  exact ⟨N, U, e, hu, ht, he, hs, hd, ae_of_all κ hm⟩

/-- Disjoint inverse images incur no multiplicity loss. -/
theorem measure_le_of_finite_patches (hS : IsCompact S)
    (hp : ∀ r > (0 : ℝ), ∃ (N : ℕ) (U : Fin N → Set V) (e : Fin N → V ≃ₜ V),
      (∀ i, IsCompact (U i)) ∧ ENNReal.ofReal θ * κ T ≤ ∑ i, κ (U i) ∧
      (∀ i, ContDiff ℝ 1 (e i)) ∧ (∀ i, (e i).symm '' U i ⊆ thickening r S) ∧
      (∀ i, ∀ x ∈ (e i).symm '' U i, |LinearMap.det (fderiv ℝ (e i) x : V →ₗ[ℝ] V)| ≤ J) ∧
      Pairwise (fun i j => Disjoint ((e i).symm '' U i) ((e j).symm '' U j))) :
    ENNReal.ofReal θ * κ T ≤ ENNReal.ofReal J * κ S := by
  suffices h : ENNReal.ofReal θ * κ T ≤ ENNReal.ofReal J * ((1 : ℕ) : ℝ≥0∞) * κ S by
    simpa using h
  apply measure_le_of_bounded_patches κ hS 1
  intro r hr
  obtain ⟨N, U, e, hu, ht, he, hs, hd, hm⟩ := hp r hr
  refine ⟨N, U, e, hu, ht, he, hs, hd, fun x => Finset.card_le_one_iff.mpr ?_⟩
  intro i j hi hj
  exact by_contra fun hij => disjoint_left.mp (hm hij)
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end InvariantGraphs
