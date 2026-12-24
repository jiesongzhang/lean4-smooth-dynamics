import SmoothDynamicsErgodic.BundleSpectrum
import RenormalisationCLT.Pesin.Defs.Regularity

/-!
# Vertical spectrum under inversion

The top vertical exponent for the inverse is attained in a pure
Oseledets space. Its negative is therefore a forward vertical exponent,
so positivity of all vertical rates is sufficient for uniform negativity
of the maximal inverse rate at almost every center.
-/

open Filter MeasureTheory Set Bundle Manifold Module
open scoped ContDiff Manifold
open SmoothDynamics SmoothDynamics.Frame
open RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
  {α β : ℝ} {proj : N → M}

set_option maxHeartbeats 1300000 in
/-- No lower bound on the positive vertical rates has to be supplied. -/
theorem ae_inverse_vertical_upper (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) {φ : M → N} (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Measurable φ)
    (hφ : Function.Semiconj φ f F)
    (hpos : ∀ᵐ x ∂μ, ∀ r ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), 0 < r) :
    ∃ b : ℝ, b < 0 ∧ ∀ᵐ x ∂μ,
      IsGreatest (verticalRates d k F.toHomeomorph.toEquiv.symm proj (φ x)) b ∧
      -b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x) := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  let u := Frame.choose d N
  let l := Frame.choose k M
  let T := f.toHomeomorph.toMeasurableEquiv
  have hT : Ergodic T μ := he
  let S := F.toHomeomorph.toEquiv
  let s := f.toHomeomorph.toEquiv
  have hF : ContMDiff I(d) I(d) 1 S := F.holder.1
  have hFi : ContMDiff I(d) I(d) 1 S.symm := F.holder_symm.1
  have hf : ContMDiff I(k) I(k) 1 s := f.holder.1
  have hfi : ContMDiff I(k) I(k) 1 s.symm := f.holder_symm.1
  have hobs : Function.Semiconj φ T.symm S.symm := by
    intro x
    apply S.injective
    exact (hφ (T.symm x)).symm.trans ((congrArg φ (T.apply_symm_apply x)).trans
      (S.apply_symm_apply _).symm)
  have hback : Function.Semiconj proj S.symm s.symm := by
    intro x
    apply s.injective
    exact (hfac (S.symm x)).symm.trans ((congrArg proj (S.apply_symm_apply x)).trans
      (s.apply_symm_apply _).symm)
  obtain ⟨mF, m, b, hb, hspec⟩ :=
    spectrum_with_frames u l hT.symm hFi hF hfi hf (hp.of_le (by simp)) hs hd hback hm hobs
  have hall : ∀ᵐ x ∂μ, IsGreatest (verticalRates d k S.symm proj (φ x)) b ∧
      -b ∈ verticalRates d k S proj (φ x) := by
    filter_upwards [hspec] with x hx
    refine ⟨hx.2, ?_⟩
    obtain ⟨U, _, hU, _, _, _, hmult, _⟩ := hx.1
    have hlt : m b < mF b := hb.1
    rw [hmult b] at hlt
    have hne : (U b ⊓ LinearMap.ker (mfderiv I(d) I(k) proj (φ x)).toLinearMap :
        Submodule ℝ _) ≠ ⊥ := by
      intro hz
      rw [hz, finrank_bot, add_zero] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨v, hv, hv'⟩ := (Submodule.ne_bot_iff _).mp hne
    exact ⟨v, hv.2, hv', (((hU.test b v).mp hv.1).resolve_left hv').2⟩
  obtain ⟨x, hx, hpx⟩ := (hall.and hpos).exists
  exact ⟨b, neg_pos.mp (hpx _ hx.2), hall⟩

end InvariantGraphs
