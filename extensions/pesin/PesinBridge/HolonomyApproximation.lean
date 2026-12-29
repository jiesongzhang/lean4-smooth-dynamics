import PesinBridge.SliceTransfer
import RenormalisationCLT.Pesin.UnstableHolonomyCover

/-!
# Transverse holonomy criteria for slice transfer

On each level, holonomy carries the reference labels to the ambient
transverse coordinates. Domination of the restricted target measure by
the pushforward suffices on compact tests. The families of approximating
maps or covers can be chosen independently on almost every level.
-/

open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology
open RenormalisationCLT.Pesin
open scoped ENNReal Classical

namespace InvariantGraphs

variable {X U : Type*} [MetricSpace X] [MetricSpace U] [MeasurableSpace U]
  {π : X → U} {A : Set X} {ν : Measure U}

section Metric

variable {V : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
  {ρ w : X → V} {κ : Measure V}

omit [MetricSpace U] in
/-- Injectivity in the target identifies the preimage of a compact test
within the reference slice. Only measurability on each individual slice
is required of the holonomy. -/
theorem SliceTransfer.of_domination (hρ : ContinuousOn ρ A)
    (H : U → V → V) (hm : ∀ u, Measurable (H u))
    (hh : ∀ u, ∀ x ∈ A ∩ π ⁻¹' {u}, H u (w x) = ρ x)
    (hi : ∀ u, InjOn ρ (A ∩ π ⁻¹' {u}))
    (hdom : ∀ᵐ u ∂ν, κ.restrict (ρ '' (A ∩ π ⁻¹' {u})) ≪
      (κ.restrict (w '' (A ∩ π ⁻¹' {u}))).map (H u)) :
    SliceTransfer ν κ A π ρ w := by
  filter_upwards [hdom] with u hu
  intro C hC hCA hlevel hzero
  have hCF : C ⊆ A ∩ π ⁻¹' {u} := fun x hx => ⟨hCA hx, hlevel x hx⟩
  have hmC := (hC.image_of_continuousOn (hρ.mono hCA)).measurableSet
  have hz : (κ.restrict (w '' (A ∩ π ⁻¹' {u}))).map (H u) (ρ '' C) = 0 := by
    rw [Measure.map_apply (hm u) hmC, Measure.restrict_apply (hm u hmC)]
    refine measure_mono_null ?_ hzero
    rintro _ ⟨hy, x, hx, rfl⟩
    obtain ⟨z, hz, he⟩ := hy
    exact ⟨z, hz, congrArg w (hi u (hCF hz) hx (he.trans (hh u x hx)))⟩
  have h := hu hz
  rwa [Measure.restrict_apply hmC, inter_eq_left.mpr (image_mono hCF)] at h

omit [MeasurableSpace U] [MeasurableSpace V] [BorelSpace V] in
private theorem compact_level_image (hA : IsCompact A) (hπ : ContinuousOn π A)
    (hw : ContinuousOn w A) (u : U) : IsCompact (w '' (A ∩ π ⁻¹' {u})) :=
  (hA.of_isClosed_subset (hπ.preimage_isClosed_of_isClosed hA.isClosed isClosed_singleton)
    inter_subset_left).image_of_continuousOn (hw.mono inter_subset_left)

/-- Local measure comparisons on finite covers of bounded multiplicity,
with source sets close to the exact preimage of the closed test set. -/
def TransverseCovers (κ : Measure V) (S T : Set V) (h : V → V) : Prop :=
  ∃ (J : ℝ≥0∞) (m : ℕ), J ≠ ∞ ∧ ∀ F : Set V, IsClosed F → ∀ r > 0,
    ∃ (N : ℕ) (P Q : Fin N → Set V),
      (∀ i, MeasurableSet (P i)) ∧
      (∀ i, P i ⊆ thickening r (S ∩ h ⁻¹' F)) ∧
      (∀ i, κ (Q i) ≤ J * κ (P i)) ∧
      F ∩ T ⊆ ⋃ i, Q i ∧
      (∀ x, {i ∈ (Finset.univ : Finset (Fin N)) | x ∈ P i}.card ≤ m)

/-- The comparison factor and multiplicity bound may depend on the level. -/
theorem SliceTransfer.of_covers [ProperSpace V] [IsFiniteMeasureOnCompacts κ]
    (hA : IsCompact A) (hπ : ContinuousOn π A) (hρ : ContinuousOn ρ A)
    (hw : ContinuousOn w A) (H : U → V → V) (hm : ∀ u, Measurable (H u))
    (hc : ∀ u, ContinuousOn (H u) (w '' (A ∩ π ⁻¹' {u})))
    (hh : ∀ u, ∀ x ∈ A ∩ π ⁻¹' {u}, H u (w x) = ρ x)
    (hi : ∀ u, InjOn ρ (A ∩ π ⁻¹' {u}))
    (hcov : ∀ᵐ u ∂ν, TransverseCovers κ (w '' (A ∩ π ⁻¹' {u}))
      (ρ '' (A ∩ π ⁻¹' {u})) (H u)) :
    SliceTransfer ν κ A π ρ w := by
  refine SliceTransfer.of_domination hρ H hm hh hi ?_
  filter_upwards [hcov] with u hu
  obtain ⟨J, m, hJ, hcov'⟩ := hu
  have hS := compact_level_image hA hπ hw u
  have hT := compact_level_image hA hπ hρ u
  let : IsFiniteMeasure (κ.restrict (ρ '' (A ∩ π ⁻¹' {u}))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hT.measure_lt_top⟩
  have hle := restrict_le_map_of_local_holonomy_covers κ κ hS hT (hm u) (hc u) J hJ m hcov'
  exact hle.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left _)

end Metric

section Vector

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ρ w : X → V} {κ : Measure V}

/-- Approximation by injective transverse maps with bounded Jacobian and
vanishing missed target measure. The domains may vary with the index. -/
def TransverseApproximation (κ : Measure V) (S T : Set V) (h : V → V) : Prop :=
  ∃ (P : ℕ → Set V) (f : ℕ → V → V) (D : ℕ → V → V →L[ℝ] V) (J : ℝ),
    (∀ n, MeasurableSet (P n)) ∧ (∀ n, P n ⊆ S) ∧ (∀ n, Measurable (f n)) ∧
    (∀ᵐ a ∂(κ.restrict S), Tendsto (fun n => f n a) atTop (𝓝 (h a))) ∧
    (∀ n, InjOn (f n) (P n)) ∧
    (∀ n, ∀ x ∈ P n, HasFDerivWithinAt (f n) (D n x) (P n) x) ∧
    (∀ n, ∀ x ∈ P n, |LinearMap.det (D n x : V →ₗ[ℝ] V)| ≤ J) ∧
    Tendsto (fun n => κ (T \ f n '' P n)) atTop (𝓝 0)

/-- Approximations and their Jacobian bounds need only exist level by level. -/
theorem SliceTransfer.of_approximation [IsAddHaarMeasure κ]
    (hA : IsCompact A) (hπ : ContinuousOn π A) (hρ : ContinuousOn ρ A)
    (hw : ContinuousOn w A) (H : U → V → V) (hm : ∀ u, Measurable (H u))
    (hh : ∀ u, ∀ x ∈ A ∩ π ⁻¹' {u}, H u (w x) = ρ x)
    (hi : ∀ u, InjOn ρ (A ∩ π ⁻¹' {u}))
    (happ : ∀ᵐ u ∂ν, TransverseApproximation κ (w '' (A ∩ π ⁻¹' {u}))
      (ρ '' (A ∩ π ⁻¹' {u})) (H u)) :
    SliceTransfer ν κ A π ρ w := by
  refine SliceTransfer.of_domination hρ H hm hh hi ?_
  filter_upwards [happ] with u hu
  obtain ⟨P, f, D, J, hP, hPS, hf, hlim, hinj, hD, hJac, hLoss⟩ := hu
  have hS := compact_level_image hA hπ hw u
  have hT := compact_level_image hA hπ hρ u
  let : IsFiniteMeasure (κ.restrict (w '' (A ∩ π ⁻¹' {u}))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  let : IsFiniteMeasure (κ.restrict (ρ '' (A ∩ π ⁻¹' {u}))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hT.measure_lt_top⟩
  exact restrict_absolutelyContinuous_of_approximate_transverse_maps κ hP hPS hf
    (hm u) hlim hinj hD hJac hLoss

end Vector

end InvariantGraphs
