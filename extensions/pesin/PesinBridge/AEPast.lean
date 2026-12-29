import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityReference
import PesinBridge.PartialEntropy

/-!
# Backward summability at a conditional sample

An anchor depends only on the label of the sample. Absolute continuity
therefore transfers summability for almost every point under the leaf
kernel to summability at almost every sampled point. No restriction on
all points of an atom is required.
-/

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
open SmoothDynamics.ConditionalPlaques

namespace InvariantGraphs

/-- Transfer a fiberwise almost sure property to the observed pair. -/
theorem ae_of_law_ac_kernel {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [MeasurableEq Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {a : X → Y} {K : Kernel Y X} {p : Y → X → Prop}
    (ha : Measurable a) (hm : MeasurableSet {x | p (a x) x})
    (hac : ∀ᵐ x ∂μ, law μ a x ≪ K (a x))
    (hs : ∀ᵐ z ∂μ.map a, ∀ᵐ y ∂K z, p z y) :
    ∀ᵐ x ∂μ, p (a x) x := by
  let L := (condExpKernel μ (mY.comap a)).comap id (measurable_id'' ha.comap_le)
  have he : L ∘ₘ μ = μ := bind_law_eq μ ha
  suffices hh : ∀ᵐ x ∂(L ∘ₘ μ), p (a x) x by rwa [he] at hh
  refine Measure.ae_comp_of_ae_ae hm ?_
  filter_upwards [hac, ae_of_ae_map ha.aemeasurable hs, ae_same_label (μ := μ) ha]
    with x hx hK ha'
  change ∀ᵐ y ∂law μ a x, p (a y) y
  filter_upwards [ha', hx.ae_le hK] with y hy hgood
  rwa [hy]

/-- Summability is measurable since the extended sum of the norms is
measurable and finite exactly at the summable real series. -/
theorem measurableSet_anchor_sum {X : Type*} [MeasurableSpace X]
    {g b : X → X} {ψ : X → ℝ} (hg : Measurable g) (hψ : Measurable ψ)
    (hb : Measurable b) :
    MeasurableSet {x | Summable (backwardLogJacTerm g ψ (b x) x)} := by
  let a (n : ℕ) (x : X) := backwardLogJacTerm g ψ (b x) x n
  have ha (n : ℕ) : Measurable (a n) :=
    ((hψ.comp (hg.iterate (n + 1))).comp hb).sub (hψ.comp (hg.iterate (n + 1)))
  have he : {x | Summable (backwardLogJacTerm g ψ (b x) x)} =
      {x | (∑' n, ‖a n x‖ₑ) = ∞}ᶜ := by
    ext x
    exact (tsum_eNorm_ne_top_iff_summable_norm.trans summable_norm_iff).symm
  rw [he]
  exact (measurableSet_eq_fun (Measurable.tsum fun n => (ha n).eNorm) measurable_const).compl

/-- Leaf-volume almost sure summability suffices for the backward series
between the anchor of the observed atom and the sample itself. -/
theorem ae_anchor_sum {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {P : MeasurablePartition X} {K : Kernel (ℕ → Bool) X}
    {g : X → X} {ψ : X → ℝ} {b : (ℕ → Bool) → X}
    (hg : Measurable g) (hψ : Measurable ψ) (hb : Measurable b)
    (hac : ∀ᵐ x ∂μ, law μ P.index x ≪ K (P.index x))
    (hs : ∀ᵐ a ∂μ.map P.index, ∀ᵐ y ∂K a, Summable (backwardLogJacTerm g ψ (b a) y)) :
    ∀ᵐ x ∂μ, Summable (backwardLogJacTerm g ψ (b (P.index x)) x) :=
  ae_of_law_ac_kernel (p := fun a y => Summable (backwardLogJacTerm g ψ (b a) y))
    P.measurable_index (measurableSet_anchor_sum hg hψ (hb.comp P.measurable_index)) hac hs

end InvariantGraphs
