import PesinBridge.TheoremAFubini
import PesinBridge.JacobianBlock

/-!
# Conditional density and entropy formula in Theorem A

For an absolutely continuous base measure the logarithmic Jacobian is
defined by ratios of volumes of shrinking backward tubes. The same
spectral cut and partitions give the conditional density, the integral
formula for fast entropy and the loss dichotomy on the graph.
-/

open ProbabilityTheory SmoothDynamics.ConditionalPlaques
open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
open scoped MeasureTheory
open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin SmoothDynamics.Frame RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  {α β : ℝ} {proj : N → M} {φ : M → N}

variable [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {a : ℝ}

set_option maxHeartbeats 2300000 in
/-- For the intrinsic logarithmic Jacobian, the normalized leaf density,
partial entropy formula and graph loss dichotomy follow at a common cut. -/
theorem theoremA_formula (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂μ, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < a)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M)) :
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
    ∃ (τ : ℝ) (du : ℕ), 0 < τ ∧ τ < a ∧ 0 < du ∧ (∀ᵐ x ∂μ,
      (∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < τ) ∧
      IsLeast (exponentsAt I(k) f x ∩ Ici τ) a ∧
      IsLeast (exponentsAt I(d) F (φ x) ∩ Ici τ) a ∧
      FastPairAt d k α β f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv proj φ τ du x) ∧
      ∃ (P : MeasurablePartition M) (B : Type) (_ : MeasurableSpace B)
          (_ : StandardBorelSpace B) (ζ : N → B),
        FastAtoms μ f.toHomeomorph.toEquiv τ P ∧
        IncreasingSubordinate μ f.toHomeomorph.toEquiv τ P.index ∧
        NameGenerates μ f.toHomeomorph.toEquiv P.index ∧
        IncreasingSubordinate (μ.map φ) F.toHomeomorph.toEquiv τ ζ ∧
        NameGenerates (μ.map φ) F.toHomeomorph.toEquiv ζ ∧
        ∃ K : Kernel (ℕ → Bool) M, IsSFiniteKernel K ∧
          (∀ᵐ x ∂μ, K (P.index x) = (μH[(du : ℝ)] : Measure M).restrict (P.atom x)) ∧
          (∀ᵐ x ∂μ, K (P.index x) univ ≠ ⊤) ∧
          (∀ᵐ x ∂μ, TubeSupport f.toHomeomorph.toEquiv τ x (K (P.index x))) ∧
          let ψ := tubeLogJacobian f.toHomeomorph.toEquiv τ du
          Measurable ψ ∧ Integrable ψ μ ∧
          (∀ᵐ x ∂μ, law μ P.index x ≪ K (P.index x)) ∧
          (∀ᵐ x ∂μ, law μ P.index x =
            normalizeReference (weightedLeaf f.toHomeomorph.toEquiv P K ψ x)) ∧
          (∀ᵐ x ∂μ, K (P.index x) ≪ law μ P.index x) ∧
          BasePartition μ f.toHomeomorph.toEquiv τ P.index ∧
          stepRate μ f.toHomeomorph.toEquiv P.index = (∫ x, ψ x ∂μ) ∧
          HasFastEntropy μ f.toHomeomorph.toEquiv τ (∫ x, ψ x ∂μ) ∧
          HasFastEntropy (μ.map φ) F.toHomeomorph.toEquiv τ
            (stepRate (μ.map φ) F.toHomeomorph.toEquiv ζ) ∧
          LossDichotomy μ (μ.map φ) f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv
            proj φ τ P.index ζ := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  obtain ⟨τ, du, hτ, hτa, hdu, hg, P, B, mB, hB, ζ, p, hb, hbn, hu, hun,
      K, hK, hk, hfin, hsup, himpl⟩ :=
    theoremA_fubini f F μ he hp hs hd hfac hm hφ hid hap ha hvert
  let g := f.toHomeomorph.toEquiv
  have hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧ FastDisk I(k) g τ x L := by
    filter_upwards [hg] with x hx
    obtain ⟨L, _, hdim, _, hL, _⟩ := hx.2.2.2
    exact ⟨L, hdim, hL⟩
  have hleast := hg.mono fun _ h => h.2.1
  let ψ := tubeLogJacobian g τ du
  have hψ : Measurable ψ := measurable_tubeLogJacobian
    (f := g) f.toHomeomorph.symm.continuous hdu τ
  have harea : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) g τ x L ∧
      ∀ u, Real.exp (ψ (L.param u)) = plaqueTransportJacobian I(k) I(k) L.param f u := by
    filter_upwards [ae_tube_jacobian f μ he hτ hτa hleast hbase] with x hx
    obtain ⟨L, hdim, hL, _, hj⟩ := hx
    exact ⟨L, hdim, hL, hj⟩
  have hblock := forwardHolderBlock_of_gap f μ he hτ hτa hleast hdu hbase
  obtain ⟨hac, hdensity⟩ := himpl hvol
  have hcut := ae_tube_subset_fastLeaf f μ he hτ hτa hleast
  obtain ⟨metric, hmet, hmet'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨metric, hmet.continuous, hmet'⟩
  obtain ⟨L, hL⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    g f.holder.1
  obtain ⟨J, hJ⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    g.symm f.holder_symm.1
  have hj := p.volumeJacobian_of_block he hτ hL hJ hcut hk hfin hac hψ hblock
    (ae_fastLeaf_area f μ hψ harea)
  exact ⟨τ, du, hτ, hτa, hdu, hg, P, B, mB, hB, ζ, p, hb, hbn, hu, hun,
    K, hK, hk, hfin, hsup, hψ, hj.integrable, hac, hdensity ψ hψ harea hblock⟩

end InvariantGraphs
