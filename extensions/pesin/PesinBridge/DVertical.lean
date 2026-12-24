import PesinBridge.WindowReverse
import PesinBridge.WindowSecant
import PesinBridge.WindowTangent
import PesinBridge.IteratedPlaque

/-!
# Vertical window control from C¹ dynamics and a derivative bound

The estimate only uses the derivative of each finite forward iterate at
the graph. Compactness converts the C¹ assumptions on the inverse base
map, the fiber dynamics in both directions, and the projection into
global Lipschitz estimates. No regularity theorem for the upstairs
Lyapunov spectrum is needed.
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
  {proj : N → M} {φ : M → N}

variable [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {b u e : ℝ}

set_option maxHeartbeats 1900000 in
theorem verticalWindowBound_of_C1 (f : M ≃ M) (F : N ≃ N)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (hi : ContMDiff I(k) I(k) 1 f.symm)
    (hF : ContMDiff I(d) I(d) 1 F) (hFi : ContMDiff I(d) I(d) 1 F.symm)
    (hp : ContMDiff I(d) I(k) 1 proj) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hvert : ∀ s : ℝ, b < s → ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, ∀ v : TangentSpace I(d) (φ x),
      mfderiv I(d) I(k) proj (φ x) v = 0 →
      ‖mfderiv I(d) I(d) (F^[m]) (φ x) v‖ ≤ Real.exp ((m : ℝ) * s) * ‖v‖)
    (hu : max 0 b < u) (heps : 0 < e) :
    VerticalWindowBound μ f φ u e := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  obtain ⟨g, hmet, hmet'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hmet.continuous, hmet'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  obtain ⟨x₀, _⟩ := (hvert (b + 1) (lt_add_one b)).exists
  let : Nonempty M := ⟨x₀⟩
  let : Nonempty N := ⟨φ x₀⟩
  obtain ⟨A⟩ := exists_collaredTangentAtlas I(d) (μ.map φ)
  obtain ⟨B⟩ := exists_collaredTangentAtlas I(k) μ
  obtain ⟨_, li⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff f.symm hi
  obtain ⟨_, lF⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff F hF
  obtain ⟨_, lFi⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff F.symm hFi
  obtain ⟨_, lπ⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff proj hp
  obtain ⟨r, hr, hru⟩ := exists_between hu
  obtain ⟨s, hs, hsr⟩ := exists_between (max_lt_iff.mp hr).2
  apply verticalWindowBound_of_local he li lF lFi lπ hm hid hφ (max_lt_iff.mp hr).1 hru heps
  have hlim := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hsr))
  have hscale : ∀ᶠ m : ℕ in atTop, 2 * A.coordinates.bound ^ 4 * Real.exp (m * s) ≤
      Real.exp (m * r) := by
    filter_upwards [hlim.eventually (eventually_ge_atTop (2 * A.coordinates.bound ^ 4))] with m h
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
    simp only [Function.comp_apply, ← Real.exp_add, mul_sub, sub_add_cancel]
  filter_upwards [hvert s hs] with x hx
  filter_upwards [hx, hscale] with m hker hc
  have hmd : MDifferentiableAt I(d) I(d) (F^[m]) (φ x) :=
    (hF.iterate m).mdifferentiable one_ne_zero _
  obtain ⟨C, hC, hsec⟩ := vertical_secant A B hmd
    (hp.mdifferentiable one_ne_zero _) (Real.exp_pos _) hker
  refine ⟨C, hC, ?_⟩
  filter_upwards [hm.continuousAt.eventually hsec] with y hy
  rw [hid x, hid y] at hy
  erw [hφ.iterate_right m x, hφ.iterate_right m y, dist_comm (φ x), dist_comm x y,
    dist_comm (F^[m] (φ x))]
  exact hy.imp_left fun h => h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end InvariantGraphs
