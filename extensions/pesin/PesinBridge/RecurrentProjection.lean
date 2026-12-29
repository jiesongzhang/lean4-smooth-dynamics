import PesinBridge.LeafDiffeomorphism
import PesinBridge.IntrinsicArea
import PesinBridge.SaturationLaws

/-!
# Smooth projection on an entire pair of fast leaves

Only the marked center has to return. The metric bound obtained on its
tube is independent of parametrizations, so we can use another pair of
immersions carrying the intrinsic topology at every parameter.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold NNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin RenormalisationCLT.PesinUnstable.Charts

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  {α β t : ℝ} {proj : N → M} {φ : M → N} {f : M ≃ M} {F : N ≃ N}

/-- Global parameters represent projection by a diffeomorphism.
On saturated leaves the section represents the inverse everywhere. -/
def RegularFastPair (d k : ℕ) {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
    [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
    (α β : ℝ) (f : M ≃ M) (F : N ≃ N) (proj : N → M) (φ : M → N)
    (t : ℝ) (du : ℕ) (x : M) : Prop :=
  ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
    L.dim = du ∧ P.dim = du ∧ FastDisk I(k) f t x L ∧ FastDisk I(d) F t (φ x) P ∧
    TubeTopology f t L.param ∧ TubeTopology F t P.param ∧
    ∃ g : E(P.dim) ≃ E(L.dim), HolderEquiv (min α β) g ∧
      (∀ u, L.param (g u) = proj (P.param u)) ∧
      (φ '' FastLeaf f t x = FastLeaf F t (φ x) → ∀ v, φ (L.param v) = P.param (g.symm v))

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {a : ℝ} {du : ℕ}

set_option maxHeartbeats 2000000 in
/-- Upgrade a center projection and a bijection of ranges at a common gap.
No absolute continuity and no recurrence of the other leaf points are required. -/
theorem ae_regular_fast_pair (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hfac : Function.Semiconj proj F f) (hm : Measurable φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (ht : 0 < t) (hta : t < a) (hf : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a)
    (hF : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(d) F (φ x) ∩ Ici t) a)
    (hg : ∀ᵐ x ∂μ, FastPairAt d k α β f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv
      proj φ t du x) :
    ∀ᵐ x ∂μ, RegularFastPair d k α β f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv
      proj φ t du x := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm, rfl⟩
  have he' : Ergodic F.toHomeomorph.toMeasurableEquiv (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj he F.toHomeomorph.continuous.measurable hφ
  have hemb := hm.measurableEmbedding hid.injective
  obtain ⟨s, hs, hgap⟩ := exists_gap_below_cut f μ he ht hta hf
  obtain ⟨S, hS, hgap'⟩ := exists_gap_below_cut F (μ.map φ) he' ht hta (hemb.ae_map_iff.mpr hF)
  obtain ⟨_, _, hbase⟩ := fastLeaf_gap_control_topology f μ he ht hs hta hgap
  obtain ⟨_, _, htotal⟩ := fastLeaf_gap_control_topology F (μ.map φ) he' ht hS hta hgap'
  obtain ⟨g, hm₁, hm₂⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hm₁.continuous, hm₂⟩
  obtain ⟨G, hn₁, hn₂⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hn₁.continuous, hn₂⟩
  obtain ⟨⟨K, hK⟩, hreg⟩ := smooth_factor F.β_le_one hp
  obtain ⟨_, hLip⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    F.toHomeomorph.toEquiv F.holder.1
  obtain ⟨_, hInv⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    f.toHomeomorph.toEquiv.symm f.holder_symm.1
  have hret := ae_tubeLower_fastLeaf (F := F.toHomeomorph.toEquiv) (f := f.toHomeomorph.toEquiv)
    he'.symm.toMeasurePreserving hLip hInv hp.continuous hfac ht
  filter_upwards [hg, hbase, hemb.ae_map_iff.mp htotal, hemb.ae_map_iff.mp hret]
    with x hx hy hz hrec
  obtain ⟨L, _, hL, htL⟩ := hy
  obtain ⟨P, _, hP, htP⟩ := hz
  have hb := hx.bijective
  rw [hL.leaf, hP.leaf] at hb
  obtain ⟨L₀, P₀, dl, dp, hL₀, hP₀, hproj, _⟩ := hx
  have hdL := (hL.dim_eq hL₀).trans dl
  have hdP := (hP.dim_eq hP₀).trans dp
  have hl := hrec (hproj.center_lower hP₀)
  rw [hP.leaf] at hl
  obtain ⟨e, heq, hr⟩ := holder_equiv_of_tubeLower f.β_pos f.β_le_one F.β_pos
    F.β_le_one hK hreg hfac htP htL (hdP.trans hdL.symm) hb
    (fun u => hl _ ⟨u, rfl⟩)
  refine ⟨L, P, hdL, hdP, hL, hP, htL, htP, e, hr, heq, ?_⟩
  intro hsat v
  rw [hL.leaf, hP.leaf] at hsat
  apply hb.injOn
  · rw [← hsat]
    exact ⟨_, ⟨v, rfl⟩, rfl⟩
  · exact ⟨_, rfl⟩
  · rw [hid _, ← heq, e.apply_symm_apply]

end InvariantGraphs
