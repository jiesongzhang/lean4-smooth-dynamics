import PesinBridge.AreaBound
import PesinBridge.BlockJacobian
import PesinBridge.TheoremADensity

/-!
# Transferring a bound from Hausdorff volume to the ambient probability

Only one direction of absolute continuity on atoms is needed. In
particular, the estimate can be used before proving a density formula.
-/

open Filter MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal MeasureTheory NNReal
open SmoothDynamics.ConditionalPlaques RenormalisationCLT.Pesin

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X ≃ X} {t : ℝ} {du : ℕ} {P : MeasurablePartition X}
    {K : Kernel (ℕ → Bool) X} {ψ : X → ℝ}

/-- No integrability assumption is needed to transfer a uniform bound. -/
theorem ae_bound_of_atom_bound {B : ℝ} (hm : Measurable ψ)
    (hac : ∀ᵐ x ∂μ, law μ P.index x ≪ K (P.index x))
    (hbound : ∀ᵐ x ∂μ, ∀ᵐ y ∂K (P.index x), |ψ y| ≤ B) :
    ∀ᵐ x ∂μ, |ψ x| ≤ B := by
  let L := (condExpKernel μ (MeasurableSpace.comap P.index inferInstance)).comap id
    (measurable_id'' P.measurable_index.comap_le)
  have he : L ∘ₘ μ = μ := bind_law_eq μ P.measurable_index
  suffices hh : ∀ᵐ x ∂(L ∘ₘ μ), |ψ x| ≤ B by rwa [he] at hh
  refine Measure.ae_comp_of_ae_ae (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const) ?_
  filter_upwards [hac, hbound] with x hx hb
  exact hx.ae_le hb

/-- It is enough to check the bound on finite-volume subsets of
typical fast leaves. -/
theorem FastAtoms.integrable_of_area_bound (p : FastAtoms μ f t P)
    (hleaf : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f t R x ⊆ FastLeaf f t x)
    (hk : ∀ᵐ x ∂μ, K (P.index x) = (μH[(du : ℝ)] : Measure X).restrict (P.atom x))
    (hfin : ∀ᵐ x ∂μ, K (P.index x) univ ≠ ∞)
    (hac : ∀ᵐ x ∂μ, law μ P.index x ≪ K (P.index x))
    (hm : Measurable ψ) {B : ℝ}
    (hbound : ∀ᵐ x ∂μ, ∀ S ⊆ FastLeaf f t x, MeasurableSet S →
      (μH[(du : ℝ)] : Measure X) S ≠ ∞ →
        ∀ᵐ y ∂(μH[(du : ℝ)] : Measure X).restrict S, |ψ y| ≤ B) :
    Integrable ψ μ := by
  refine Integrable.of_bound hm.aestronglyMeasurable B ?_
  simp only [Real.norm_eq_abs]
  refine ae_bound_of_atom_bound hm hac ?_
  filter_upwards [p.leaf hleaf, hk, hfin, hbound] with x hx hK hf hb
  rw [hK, Measure.restrict_apply_univ] at hf
  rw [hK]
  exact hb _ (fun y hy => hx y hy) (P.measurable_index (measurableSet_singleton _)) hf

/-- The area identity and a forward block now suffice. Bi-Lipschitz
bounds give integrability through the atoms and sublinear waiting times
give distortion on full tubes. -/
theorem FastAtoms.volumeJacobian_of_block (p : FastAtoms μ f t P)
    (he : Ergodic f μ) (ht : 0 < t)
    {L J : ℝ≥0} (hl : LipschitzWith L f) (hi : LipschitzWith J f.symm)
    (hleaf : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f t R x ⊆ FastLeaf f t x)
    (hk : ∀ᵐ x ∂μ, K (P.index x) = (μH[(du : ℝ)] : Measure X).restrict (P.atom x))
    (hfin : ∀ᵐ x ∂μ, K (P.index x) univ ≠ ∞)
    (hac : ∀ᵐ x ∂μ, law μ P.index x ≪ K (P.index x))
    (hm : Measurable ψ) (hb : ForwardHolderBlock μ f t ψ)
    (ha : ∀ᵐ x ∂μ, (((μH[(du : ℝ)] : Measure X).restrict (FastLeaf f t x)).withDensity
      (fun y => ENNReal.ofReal (Real.exp (ψ y)))).map f =
      (μH[(du : ℝ)] : Measure X).restrict (FastLeaf f t (f x))) :
    VolumeJacobian μ f t du ψ := by
  apply hb.volumeJacobian he hi.continuous.measurable ht hm _ ha
  obtain ⟨B, _, hB⟩ := ae_area_bound hl hi du
  refine p.integrable_of_area_bound hleaf hk hfin hac hm (B := B) ?_
  filter_upwards [ha] with x hx S hS hs hfinS
  have heq : f '' FastLeaf f t x = FastLeaf f t (f x) := by
    rw [fastLeaf_eq, fastLeaf_eq]
    exact SmoothDynamics.FastLeaves.image_leaf f t x
  exact hB hm hx (mapsTo_iff_image_subset.mpr heq.subset) hS hs hfinS

end InvariantGraphs
