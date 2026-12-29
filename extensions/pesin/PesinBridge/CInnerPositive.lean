import PesinBridge.CInnerVertical
import PesinBridge.CInnerInverse
import PesinBridge.WindowSecant
import PesinBridge.WindowTangent
import PesinBridge.IteratedPlaque

/-!
# A positive decay rate when all vertical exponents are positive

Apply long inverse iterates in the total space. Their secants are
controlled by the largest inverse vertical exponent or by the projected
distance. Both terms contract along a sufficiently small base tube.
-/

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
  {b t s : ℝ}

set_option maxHeartbeats 2000000 in
/-- The target rate can be any positive number strictly below the base
rate and the smallest positive vertical rate. -/
theorem tube_lift_of_inverse_bound (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hvert : ∀ᵐ x ∂μ, ∀ q ∈ verticalRates d k F.toHomeomorph.toEquiv.symm proj (φ x), q ≤ b)
    (hs : 0 < s) (hst : s < t) (hsb : s < -b) :
    ∃ δ > 0, ∃ R : M → ℝ, Measurable R ∧ ∀ᵐ x ∂μ,
      0 < R x ∧ MapsTo φ (Tube f.toHomeomorph.toEquiv t δ x)
        (Tube F.toHomeomorph.toEquiv s (R x) (φ x)) := by
  let T := f.toHomeomorph.toMeasurableEquiv
  let G : C1PlusHolderDiffeo I(d) N β :=
    ⟨F.toDiffeomorph.symm, F.β_pos, F.β_le_one, F.holder_symm, F.holder⟩
  have hgi : Function.Semiconj φ f.toHomeomorph.toEquiv.symm F.toHomeomorph.toEquiv.symm := by
    intro x
    apply F.toHomeomorph.toEquiv.injective
    exact (hφ (T.symm x)).symm.trans ((congrArg φ (T.apply_symm_apply x)).trans
      (F.toHomeomorph.toEquiv.apply_symm_apply _).symm)
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm.measurable, rfl⟩
  have he' : Ergodic G (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj (show Ergodic T μ from he).symm
      G.toHomeomorph.continuous.measurable hgi
  obtain ⟨g, hmet, hmet'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hmet.continuous, hmet'⟩
  obtain ⟨metric, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨metric, hG.continuous, hG'⟩
  obtain ⟨A⟩ := exists_collaredTangentAtlas I(d) (μ.map φ)
  obtain ⟨B⟩ := exists_collaredTangentAtlas I(k) μ
  obtain ⟨_, hF⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    F.toHomeomorph.toEquiv F.holder.1
  obtain ⟨_, hFi⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    F.toHomeomorph.toEquiv.symm F.holder_symm.1
  obtain ⟨r, hr, hrs⟩ := exists_between
    (max_lt (show b < -s by linarith only [hsb]) (neg_lt_neg hst))
  obtain ⟨q, hq, hqr⟩ := exists_between (max_lt_iff.mp hr).1
  apply tube_lift_of_inverse_local he T.symm.measurable hF hFi hm hgi hs
    (max_lt_iff.mp hr).2.le hrs
  have hlim := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hqr))
  have hscale : ∀ᶠ m : ℕ in atTop, 2 * A.coordinates.bound ^ 4 * Real.exp (m * q) ≤
      Real.exp (m * r) := by
    filter_upwards [hlim.eventually (eventually_ge_atTop (2 * A.coordinates.bound ^ 4))] with m h
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
    simp only [Function.comp_apply, ← Real.exp_add, mul_sub, sub_add_cancel]
  filter_upwards [ae_vertical_tangent_bound G μ he' hm hvert hq] with x hx
  filter_upwards [hx, hscale] with m hker hc
  have hmd : MDifferentiableAt I(d) I(d) (G^[m]) (φ x) :=
    ((G.holder.iterate G.β_pos.le m).1 _).mdifferentiableAt one_ne_zero
  obtain ⟨C, hC, hsec⟩ := vertical_secant A B hmd
    ((hp _).mdifferentiableAt (by simp)) (Real.exp_pos _) hker
  refine ⟨C, hC, ?_⟩
  filter_upwards [hm.continuousAt.eventually hsec] with y hy
  rw [hid x, hid y] at hy
  erw [hgi.iterate_right m x, hgi.iterate_right m y, dist_comm (φ x), dist_comm x y,
    dist_comm (G^[m] (φ x))]
  exact hy.imp_left fun h => h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

/-- An initial positive exponential rate exists without a priori Hölder
regularity of the invariant section. -/
theorem tube_lift_of_vertical_positive (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hpos : ∀ᵐ x ∂μ, ∀ r ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), 0 < r)
    (ht : 0 < t) :
    ∃ s : ℝ, 0 < s ∧ s < t ∧ ∃ δ > 0, ∃ R : M → ℝ, Measurable R ∧ ∀ᵐ x ∂μ,
      0 < R x ∧ MapsTo φ (Tube f.toHomeomorph.toEquiv t δ x)
        (Tube F.toHomeomorph.toEquiv s (R x) (φ x)) := by
  obtain ⟨b, hb, hspec⟩ := ae_inverse_vertical_upper f F μ he hp hs hd hfac hm.measurable hφ hpos
  obtain ⟨s, hs', hst⟩ := exists_between (lt_min ht (neg_pos.mpr hb))
  obtain ⟨hst', hsb⟩ := lt_min_iff.mp hst
  exact ⟨s, hs', hst', tube_lift_of_inverse_bound f F μ he hp hm hφ hid
    (hspec.mono fun _ hx _ h => hx.1.2 h) hs' hst' hsb⟩

end InvariantGraphs
