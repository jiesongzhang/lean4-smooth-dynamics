import PesinBridge.UniformPair
import PesinBridge.TubeGlobal
import PesinBridge.TubeLocal
import PesinBridge.BiLipschitz

/-!
# An entire fast leaf projects bijectively

The argument uses recurrence to sets defined by two rational radii and a
single fixed exponential rate. The conclusion concerns every point of the
leaf. Identifying the given section with this inverse is a separate question.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Frame RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {α β a : ℝ} {proj : N → M}

set_option maxHeartbeats 1500000 in
/-- Over almost every base point the projection between *entire* fast
leaves is bijective. It is locally a diffeomorphism in leaf coordinates
at the marked center. All cuts in the displayed interval work at once. -/
theorem bijective_fast_projection (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) {φ : M → N} (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Measurable φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂μ, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < a) :
    ∃ (σ τ : ℝ) (du : ℕ), 0 < σ ∧ σ < τ ∧ τ < a ∧ 0 < du ∧ ∀ᵐ x ∂μ,
      (∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < σ) ∧
      IsLeast (exponentsAt I(k) f x ∩ Ioi σ) a ∧
      IsLeast (exponentsAt I(d) F (φ x) ∩ Ioi σ) a ∧
      ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
        L.dim = du ∧ P.dim = du ∧ FastDisk I(k) f.toHomeomorph.toEquiv τ x L ∧
        FastDisk I(d) F.toHomeomorph.toEquiv τ (φ x) P ∧ DiskProjection proj P L ∧
        BijOn proj (range P.param) (range L.param) ∧
        ∀ t ∈ Ioo σ a, FastLeaf f.toHomeomorph.toEquiv t x = range L.param ∧
          FastLeaf F.toHomeomorph.toEquiv t (φ x) = range P.param := by
  obtain ⟨σ, τ, du, hσ, hστ, hτa, hdu, hpair⟩ :=
    uniform_projection_of_submersion f F μ he hp hs hd hfac hm hφ hid hap ha hvert
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm, rfl⟩
  have : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he' : Ergodic F.toHomeomorph.toMeasurableEquiv (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj he F.toHomeomorph.continuous.measurable hφ
  have hret := ae_tube_returns (F := F.toHomeomorph.toEquiv) (f := f.toHomeomorph.toEquiv)
    he'.symm.toMeasurePreserving f.toHomeomorph.symm.continuous
    F.toHomeomorph.symm.continuous hp.continuous τ
  obtain ⟨u, hu, hut⟩ := exists_between hστ
  refine ⟨σ, τ, du, hσ, hστ, hτa, hdu, ?_⟩
  filter_upwards [hpair, ae_of_ae_map hm.aemeasurable hret] with x hx hrec
  obtain ⟨hv, hl, h₁, L, P, hdim, hdim', hL, hP, hproj, hgap⟩ := hx
  refine ⟨hv, hl, h₁, L, P, hdim, hdim', hL, hP, hproj, ?_, hgap⟩
  obtain ⟨R₀, hR₀, hR⟩ := hproj.tubeGood hP hL (hid x)
  obtain ⟨R, hR', hR''⟩ := exists_rat_btwn hR₀
  obtain ⟨r₀, hr₀, hr⟩ := hR _ hR' hR''
  obtain ⟨r, hr', hr''⟩ := exists_rat_btwn hr₀
  have hreturn := hrec R r (hr _ hr' hr'')
  have heq := (hgap u ⟨hu, hut.trans hτa⟩).2.trans hP.leaf.symm
  have hmap := hproj.maps
  rw [← hP.leaf, ← hL.leaf] at hmap ⊢
  have hm' : MapsTo proj (FastLeaf F.toHomeomorph.toEquiv τ (φ x))
      (FastLeaf f.toHomeomorph.toEquiv τ (proj (φ x))) := by rwa [hid x]
  have hbij := bijOn_fastLeaf_of_returns hfac (hσ.trans hστ).le hut heq.le hm' hR' hr' hreturn
  rwa [hid x] at hbij

end InvariantGraphs
