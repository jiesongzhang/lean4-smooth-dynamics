import PesinBridge.JacobianBlock
import PesinBridge.AtomBound

/-!
# Fast entropy and conditional density at a prescribed spectral cut

The logarithmic Jacobian is defined by volume ratios on shrinking backward
tubes. Its integral computes fast entropy at the given cut. A generating
partition realizes that rate and its conditional laws have explicit densities
with respect to Hausdorff measure on the atoms.
-/

open ProbabilityTheory SmoothDynamics.ConditionalPlaques
open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    [CompactSpace M] [ConnectedSpace M] {α t a : ℝ}

set_option maxHeartbeats 2000000 in
/-- For an absolutely continuous ergodic probability, a positive gap gives the
fast entropy formula and equivalence of conditional and leaf measures. -/
theorem fast_entropy_of_spectrum (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M)) :
    ∃ du : ℕ, 0 < du ∧
      let ψ := tubeLogJacobian f.toHomeomorph.toEquiv t du
      Measurable ψ ∧ Integrable ψ μ ∧
      HasFastEntropy μ f.toHomeomorph.toEquiv t (∫ x, ψ x ∂μ) ∧
      ∃ (P : MeasurablePartition M) (K : Kernel (ℕ → Bool) M), IsSFiniteKernel K ∧
        FastAtoms μ f.toHomeomorph.toEquiv t P ∧
        IncreasingSubordinate μ f.toHomeomorph.toEquiv t P.index ∧
        NameGenerates μ f.toHomeomorph.toEquiv P.index ∧
        BasePartition μ f.toHomeomorph.toEquiv t P.index ∧
        stepRate μ f.toHomeomorph.toEquiv P.index = (∫ x, ψ x ∂μ) ∧
        (∀ᵐ x ∂μ, K (P.index x) = (μH[(du : ℝ)] : Measure M).restrict (P.atom x)) ∧
        (∀ᵐ x ∂μ, K (P.index x) univ ≠ ⊤) ∧
        (∀ᵐ x ∂μ, TubeSupport f.toHomeomorph.toEquiv t x (K (P.index x))) ∧
        (∀ᵐ x ∂μ, law μ P.index x ≪ K (P.index x)) ∧
        (∀ᵐ x ∂μ, K (P.index x) ≪ law μ P.index x) ∧
        (∀ᵐ x ∂μ, law μ P.index x =
          normalizeReference (weightedLeaf f.toHomeomorph.toEquiv P K ψ x)) := by
  obtain ⟨du, hdu, hfu, hψ, htop, harea⟩ := fastFubini_of_spectrum f μ he ht hta hg hvol
  let g := f.toHomeomorph.toEquiv
  have hc : Continuous g := f.toHomeomorph.continuous
  have hi : Continuous g.symm := f.toHomeomorph.symm.continuous
  have hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧ FastDisk I(k) g t x L := by
    filter_upwards [htop] with x hx
    obtain ⟨L, hdim, hL, _⟩ := hx
    exact ⟨L, hdim, hL⟩
  have hleaf : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, FastDisk I(k) g t x L := by
    filter_upwards [hbase] with x hx
    obtain ⟨L, _, hL⟩ := hx
    exact ⟨L, hL⟩
  have hcut := ae_tube_subset_fastLeaf f μ he ht hta hg
  obtain ⟨P, hinc, hin, hout, hb⟩ := exists_fast_partition he hc hi ht hleaf
  have p : FastAtoms μ g t P := ⟨hinc, hin, hout, hb⟩
  have hgen := nameGenerates_of_fast (f := g) he.toMeasurePreserving hi.measurable
    P.measurable_index hinc ht (p.leaf hcut)
  obtain ⟨K, hK, hk, hfin, hcar, hsup⟩ := FastAtoms.reference f μ he ht hdu hbase p
  have hac := hfu.law_ac p hk
  have habs : ∀ᵐ x ∂μ, law μ P.index x ≪ K (P.index x) := by
    filter_upwards [hk, hac, ae_same_label (μ := μ) P.measurable_index] with x hx h hmem
    rw [hx]
    have h' := h.restrict (P.atom x)
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at h'
  have hblock := forwardHolderBlock_of_gap f μ he ht hta hg hdu hbase
  obtain ⟨metric, hmet, hmet'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨metric, hmet.continuous, hmet'⟩
  obtain ⟨L, hL⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    g f.holder.1
  obtain ⟨J, hJ⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    g.symm f.holder_symm.1
  have hj := p.volumeJacobian_of_block he ht hL hJ hcut hk hfin habs hψ hblock harea
  have j := hj.on_atoms p he.toMeasurePreserving hcut hk hfin hcar hsup hac
  have q := j.base p he hc hi.measurable ht hj.integrable hcut
  obtain ⟨hstep, hrate⟩ := j.entropy p he hc hi.measurable ht hj.integrable
  have hent := q.subordinate.entropy he.toMeasurePreserving hi ht hstep
  rw [hrate] at hent
  exact ⟨du, hdu, hψ, hj.integrable, hent, P, K, hK, p, q.subordinate, hgen, q, hrate,
    hk, hfin, hsup, habs, j.reverse_ac p he hc hi.measurable ht,
    j.density p he hc hi.measurable ht⟩

end InvariantGraphs
