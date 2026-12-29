import PesinBridge.WindowReverse
import PesinBridge.WindowSecant
import PesinBridge.WindowTangent
import PesinBridge.IteratedPlaque

/-!
# Vertical control from the Lyapunov rates of an invariant graph

Choose an intermediate rate strictly between the vertical spectrum and
the desired exponent. Finite atlas distortion disappears in the long
iterate. A single long iterate with a small exceptional set suffices.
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
  {b u e : ℝ}

set_option maxHeartbeats 1900000 in
theorem verticalWindowBound_of_rates (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hvert : ∀ᵐ x ∂μ, ∀ q ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), q ≤ b)
    (hu : max 0 b < u) (heps : 0 < e) :
    VerticalWindowBound μ f.toHomeomorph.toEquiv φ u e := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm.measurable, rfl⟩
  have he' : Ergodic F (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj he F.toHomeomorph.continuous.measurable hφ
  obtain ⟨g, hmet, hmet'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hmet.continuous, hmet'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  obtain ⟨A⟩ := exists_collaredTangentAtlas I(d) (μ.map φ)
  obtain ⟨B⟩ := exists_collaredTangentAtlas I(k) μ
  obtain ⟨_, hi⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    f.toHomeomorph.toEquiv.symm f.holder_symm.1
  obtain ⟨_, hF⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    F.toHomeomorph.toEquiv F.holder.1
  obtain ⟨_, hFi⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    F.toHomeomorph.toEquiv.symm F.holder_symm.1
  obtain ⟨_, hπ⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    proj (hp.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
  obtain ⟨r, hr, hru⟩ := exists_between hu
  obtain ⟨s, hs, hsr⟩ := exists_between (max_lt_iff.mp hr).2
  apply verticalWindowBound_of_local he hi hF hFi hπ hm hid hφ (max_lt_iff.mp hr).1 hru heps
  have hlim := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hsr))
  have hscale : ∀ᶠ m : ℕ in atTop, 2 * A.coordinates.bound ^ 4 * Real.exp (m * s) ≤
      Real.exp (m * r) := by
    filter_upwards [hlim.eventually (eventually_ge_atTop (2 * A.coordinates.bound ^ 4))] with m h
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
    simp only [Function.comp_apply, ← Real.exp_add, mul_sub, sub_add_cancel]
  filter_upwards [ae_vertical_tangent_bound F μ he' hm hvert hs] with x hx
  filter_upwards [hx, hscale] with m hker hc
  have hmd : MDifferentiableAt I(d) I(d) (F^[m]) (φ x) :=
    ((F.holder.iterate F.β_pos.le m).1 _).mdifferentiableAt one_ne_zero
  obtain ⟨C, hC, hsec⟩ := vertical_secant A B hmd
    ((hp _).mdifferentiableAt (by simp)) (Real.exp_pos _) hker
  refine ⟨C, hC, ?_⟩
  filter_upwards [hm.continuousAt.eventually hsec] with y hy
  rw [hid x, hid y] at hy
  erw [hφ.iterate_right m x, hφ.iterate_right m y, dist_comm (φ x), dist_comm x y,
    dist_comm (F^[m] (φ x))]
  exact hy.imp_left fun h => h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end InvariantGraphs
