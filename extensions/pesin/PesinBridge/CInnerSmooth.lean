import PesinBridge.CInnerBlocks
import PesinBridge.WindowSecant
import PesinBridge.WindowTangent
import PesinBridge.IteratedPlaque
import PesinBridge.Tube

/-!
# Inner radius estimate from the largest base exponent

If u exceeds the top exponent then an ambient ball of radius exp(-u n)
at the past center is mapped inside every fixed finite tube of rate t < u.
No derivative estimate along a measurable family of leaves is assumed.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped Topology ContDiff Manifold
open SmoothDynamics.Pesin SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M] [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    [IsRiemannianManifold I(k) M] {α A u : ℝ}

set_option maxHeartbeats 1250000 in
/-- Uniform in all second endpoints and in every intermediate depth.
The full-measure set can be chosen before the tube rate and radius. -/
theorem ae_inner_exp_bound (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (hmax : ∀ᵐ x ∂μ, ∀ q ∈ exponentsAt I(k) f x, q ≤ A) (hu : max 0 A < u) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, t < u → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ y : M,
      dist (f.toHomeomorph.toEquiv.symm^[n] x) (f.toHomeomorph.toEquiv.symm^[n] y) ≤
        Real.exp (-u * n) →
      ∀ i ≤ n, dist (f.toHomeomorph.toEquiv.symm^[i] x)
        (f.toHomeomorph.toEquiv.symm^[i] y) < δ * Real.exp (-t * i) := by
  obtain ⟨g, hmet, hmet'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hmet.continuous, hmet'⟩
  obtain ⟨B⟩ := exists_collaredTangentAtlas I(k) μ
  obtain ⟨_, hf⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    f.toHomeomorph.toEquiv f.holder.1
  obtain ⟨_, hi⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    f.toHomeomorph.toEquiv.symm f.holder_symm.1
  obtain ⟨r, hr, hru⟩ := exists_between hu
  obtain ⟨s, hs, hsr⟩ := exists_between (max_lt_iff.mp hr).2
  apply ae_inner_exp_bound_of_local he hf hi (max_lt_iff.mp hr).1 hru
  have hlim := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hsr))
  have hscale : ∀ᶠ m : ℕ in atTop, 2 * B.coordinates.bound ^ 4 * Real.exp (m * s) ≤
      Real.exp (m * r) := by
    filter_upwards [hlim.eventually (eventually_ge_atTop (2 * B.coordinates.bound ^ 4))] with m h
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
    simp only [Function.comp_apply, ← Real.exp_add, mul_sub, sub_add_cancel]
  filter_upwards [ae_forward_tangent_rate f μ he, hmax] with x hx hmx
  let T := fun m : ℕ => (mfderiv I(k) I(k) (f^[m]) x).toLinearMap
  have h (v : TangentSpace I(k) x) (hv : v ≠ 0) :
      ∃ q ≤ A, HasRate (fun m => ‖T m v‖) q := by
    obtain ⟨q, hq⟩ := hx v hv
    exact ⟨q, hmx q ⟨v, hv, hq.2⟩, hq⟩
  filter_upwards [eventually_norm_le_exp_of_rates T hs h, hscale] with m hder hc
  have hmd : MDifferentiableAt I(k) I(k) (f^[m]) x :=
    ((f.holder.iterate f.β_pos.le m).1 _).mdifferentiableAt one_ne_zero
  obtain ⟨C, _, hsec⟩ := vertical_secant B B hmd
    (show MDifferentiableAt I(k) I(k) (fun _ => x) x from mdifferentiableAt_const)
    (Real.exp_pos ((m : ℝ) * s)) (fun v _ => hder v)
  filter_upwards [hsec] with y hy
  change dist (f^[m] x) (f^[m] y) ≤ _
  rw [dist_comm (f^[m] x), dist_comm x]
  rcases hy with h₁ | h₂
  · exact h₁.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · simp only [dist_self, mul_zero] at h₂
    exact h₂.trans (mul_nonneg (Real.exp_pos _).le dist_nonneg)

/-- A uniform lower bound on the past distance to the boundary of a disk
around the starting center. This also holds for points outside the leaf. -/
theorem ae_inner_boundary (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (hmax : ∀ᵐ x ∂μ, ∀ q ∈ exponentsAt I(k) f x, q ≤ A) (hu : max 0 A < u) :
    ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ y : M, δ ≤ dist x y →
      Real.exp (-u * n) < dist (f.toHomeomorph.toEquiv.symm^[n] x)
        (f.toHomeomorph.toEquiv.symm^[n] y) := by
  filter_upwards [ae_inner_exp_bound f μ he hmax hu] with x hx δ hδ
  filter_upwards [hx 0 (max_lt_iff.mp hu).1 δ hδ] with n hn y hy
  exact lt_of_not_ge fun h => hy.not_gt (by simpa using hn y h 0 (Nat.zero_le n))

end InvariantGraphs
