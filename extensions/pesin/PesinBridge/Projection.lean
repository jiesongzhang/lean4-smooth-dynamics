import PesinBridge.Paired
import PesinBridge.Transfer
import PesinBridge.Composition
import PesinBridge.SmoothFactor
import PesinBridge.LocalInverse

/-!
# Projection of fast disks through a smooth factor

The lift is constructed in the leaf topology before using the inverse
function theorem. The hypotheses do not assume saturation of the graph
or differentiability of the invariant section.
-/

open Filter Topology MeasureTheory Set Bundle Manifold Module
open scoped ContDiff Manifold NNReal
open SmoothDynamics SmoothDynamics.Pesin SmoothDynamics.Frame
open RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  {α β a b τ : ℝ} {proj : N → M}

/-- The two parametrizations have the same dimension. The projection in
their local coordinates has a C¹⁺β inverse at the center. -/
structure DiskProjection (proj : N → M)
    (P : ImmersedLeaf I(d) N β) (L : ImmersedLeaf I(k) M α) : Prop where
  maps : MapsTo proj (range P.param) (range L.param)
  dim_eq : P.dim = L.dim
  tangent : BijOn (mfderiv I(d) I(k) proj (P.param 0))
    (range (mfderiv I(P.dim) I(d) P.param 0))
    (range (mfderiv I(L.dim) I(k) L.param 0))
  lift : ∃ g : E(P.dim) → E(L.dim), LocalDiffeoAtZero β g ∧
    ∀ᶠ u in 𝓝 0, L.param (g u) = proj (P.param u)

variable [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]

/-- A pointwise form that needs no ergodicity and no spectrum data. -/
theorem diskProjection_of_tangent {T : N ≃ N} {S : M ≃ M}
    {x : M} {z : N} {P : ImmersedLeaf I(d) N β} {L : ImmersedLeaf I(k) M α}
    (hP : FastDisk I(d) T τ z P) (hL : FastDisk I(k) S τ x L)
    {K : ℝ≥0} (hK : LipschitzWith K proj) (hfac : Function.Semiconj proj T S)
    (hx : proj z = x) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hp : IsC1PlusHolder I(d) I(k) β proj)
    (hbij : BijOn (mfderiv I(d) I(k) proj z)
      (range (mfderiv I(P.dim) I(d) P.param 0))
      (range (mfderiv I(L.dim) I(k) L.param 0))) : DiskProjection proj P L := by
  have hc : P.param 0 = z := hP.center
  have hc' : proj (P.param 0) = L.param 0 := (congrArg proj hc).trans (hx.trans hL.center.symm)
  obtain ⟨_, hu, _⟩ := hP.control
  obtain ⟨e, hd, he⟩ := hL.control
  have he' : ContMDiffAt I(k) I(L.dim) ∞ e (proj (P.param 0)) := by rwa [hc, hx]
  obtain ⟨h0, _, hgerm⟩ := hu.local_lift hd hfac hK hc'
  obtain ⟨hg, hh⟩ := projected_param_holder hβ.le hβ₁ P.holder hp he'
  have hb : BijOn (mfderiv I(d) I(k) proj (P.param 0))
      (range (mfderiv I(P.dim) I(d) P.param 0))
      (range (mfderiv I(L.dim) I(k) L.param 0)) := by
    subst z
    exact hbij
  obtain ⟨hD, hdim⟩ := leaf_projection_deriv P L hg h0 hp.1 hgerm hb
  refine ⟨?_, hdim, hb, _, LocalDiffeoAtZero.of_bijective hβ.le h0 hg hh hD, hgerm⟩
  rw [← hP.leaf, ← hL.leaf, fastLeaf_eq, fastLeaf_eq, ← hx]
  exact FastLeaves.mapsTo_of_semiconj hfac hK

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]

set_option maxHeartbeats 1300000 in
/-- Projection from a pair of multiplicity tables. Both leaves have a
common, almost surely constant positive dimension. -/
theorem projection_of_spectrum (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) {φ : M → N} (hp : ContMDiff I(d) I(k) ∞ proj)
    (hfac : Function.Semiconj proj F f) (hm : Measurable φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    {mF m : ℝ → ℕ} (hsp : ∀ᵐ x ∂μ, SpectrumAt d k F.toHomeomorph.toEquiv
      f.toHomeomorph.toEquiv proj mF m (φ x))
    (hb : IsGreatest {r | m r < mF r} b) (ha : 0 < m a) (hap : 0 < a) (hba : b < a) :
    ∃ σ τ : ℝ, max 0 b < σ ∧ σ < τ ∧ τ < a ∧ RankGap m σ a ∧ RankGap mF σ a ∧
      ∃ du : ℕ, 0 < du ∧ ∀ᵐ x ∂μ,
        ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
          L.dim = du ∧ P.dim = du ∧ FastDisk I(k) f.toHomeomorph.toEquiv τ x L ∧
          FastDisk I(d) F.toHomeomorph.toEquiv τ (φ x) P ∧ DiskProjection proj P L := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  obtain ⟨⟨K, hK⟩, hreg⟩ := smooth_factor F.β_le_one hp
  obtain ⟨s, t, hs, hst, hta, h₁, h₂, du, _, hu, _, h⟩ :=
    paired_fast_disks f F μ he hK hfac hm hφ hid hsp hb ha hap hba
  refine ⟨s, t, hs, hst, hta, h₁, h₂, du, hu, ?_⟩
  filter_upwards [h] with x hx
  obtain ⟨L, P, hd, _, hL, hP, _, hbij⟩ := hx
  have hdisk := diskProjection_of_tangent hP hL hK hfac (hid x) F.β_pos F.β_le_one hreg hbij
  exact ⟨L, P, hd, hdisk.dim_eq.trans hd, hL, hP, hdisk⟩

end InvariantGraphs
