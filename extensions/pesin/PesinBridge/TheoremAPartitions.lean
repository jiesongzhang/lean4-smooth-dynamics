import PesinBridge.FastAtoms
import PesinBridge.FastPartition
import PesinBridge.TubeLeaf

/-!
# Increasing subordinate generators for both measures in Theorem A

The geometry alone constructs both generators. No absolute continuity,
Jacobian, entropy or leaf-volume assumption enters their construction.
The last implication records the loss criterion for this same pair once
the two remaining measure-theoretic properties are known.
-/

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

set_option maxHeartbeats 2000000 in
/-- Construct the cut and both generating partitions simultaneously. -/
theorem theoremA_partitions (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂μ, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < a) :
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
        (BasePartition μ f.toHomeomorph.toEquiv τ P.index →
          LossDichotomy μ (μ.map φ) f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv
            proj φ τ P.index ζ) := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  obtain ⟨τ, du, hτ, hτa, hdu, hg⟩ :=
    graph_germ_criterion f F μ he hp hs hd hfac hm hφ hid hap ha hvert
  obtain ⟨g, hmet, hmet'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hmet.continuous, hmet'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  obtain ⟨K, hK⟩ := (smooth_factor (β := 1) le_rfl hp).1
  let g := f.toHomeomorph.toEquiv
  let G := F.toHomeomorph.toEquiv
  have hc : Continuous g := f.toHomeomorph.continuous
  have hi : Continuous g.symm := f.toHomeomorph.symm.continuous
  have hI : Continuous G.symm := F.toHomeomorph.symm.continuous
  have hF : Measurable G := F.toHomeomorph.continuous.measurable
  have hg' : ∀ᵐ x ∂μ, FastPairAt d k α β g G proj φ τ du x := hg.mono fun _ h => h.2.2.2
  have hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, FastDisk I(k) g τ x L := by
    filter_upwards [hg'] with x hx
    obtain ⟨L, _, _, _, hL, _⟩ := hx
    exact ⟨L, hL⟩
  have hup : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(d) N β, FastDisk I(d) G τ (φ x) L := by
    filter_upwards [hg'] with x hx
    obtain ⟨_, L, _, _, _, hL, _⟩ := hx
    exact ⟨L, hL⟩
  have hcut := ae_tube_subset_fastLeaf f μ he hτ hτa (hg.mono fun _ h => h.2.1)
  obtain ⟨P, hinc, hin, hout, hblock⟩ := exists_fast_partition he hc hi hτ hbase
  have p : FastAtoms μ g τ P := ⟨hinc, hin, hout, hblock⟩
  have ha := P.measurable_index
  have hsub := p.leaf hcut
  have hgen := nameGenerates_of_fast (f := g) he.toMeasurePreserving hi.measurable ha hinc hτ hsub
  obtain ⟨B, mB, hB, b, Z, hb, href, hbi, hZ, hcode⟩ :=
    exists_increasing_lift_label hK.continuous hm.measurable hI hi.measurable he.toMeasurePreserving
      hφ (hg'.mono fun _ hx => hx.bijective) ha hsub hinc
  have hr : FastRefinement μ g G τ φ P.index b := ⟨hb, href, hbi, Z, hZ, hcode⟩
  have hs' := hr.graph_subordinate hK hm hid hfac p.inner hup
  have hproj := hK.continuous.measurable
  refine ⟨τ, du, hτ, hτa, hdu, hg, P, B, mB, hB, b ∘ proj, p, p.subordinate hcut,
    hgen, ⟨hb.comp hproj, graph_increasing hfac hbi, hs'⟩,
    graph_nameGenerates hproj hm.measurable hid hfac (hgen.of_refinement href), ?_⟩
  intro q
  have comp := hr.comparison he.toMeasurePreserving hi.measurable hF hproj
    hm.measurable hid hfac hφ hτ ha hinc hsub q.bounded
  have heq := comp.conditional.trans
    (conditional_fast_iff_saturation hm hid hg' ha hsub q.support)
  refine ⟨hs', comp, heq, ?_⟩
  constructor
  · intro h
    exact ae_not_saturated he hI hm hF hφ hid hτ hg' (fun he' => h.ne' (heq.mpr he'))
  · intro h
    refine comp.nonneg.lt_of_ne fun e => ?_
    obtain ⟨_, hn, hy⟩ := (h.and (heq.mp e.symm)).exists
    exact hn hy

end InvariantGraphs
