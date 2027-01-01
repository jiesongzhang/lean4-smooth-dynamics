/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NeutralAction
public import SmoothDynamics.RankOne.JetEmbedding
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Orbit differentials in exponential coordinates

If the stabilizer is discrete, a vanishing tangent vector of the orbit
map would give a constant orbit along a short one-parameter subgroup.
Thus the orbit admits a smooth local left inverse.
-/

@[expose] public section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along a one-parameter subgroup, translating the initial velocity
transports it to the velocity at every sufficiently small time. -/
theorem injective_orbit_derivative {O : P → E} (ho : DifferentiableAt ℝ O 0)
    (hfree : ∀ᶠ u in 𝓝 (0 : P), O u = O 0 → u = 0)
    (T : P → E → E) (ht : ∀ u, DifferentiableAt ℝ (T u) (O 0))
    (hlaw : ∀ v : P, ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ s : ℝ in 𝓝 0,
      O ((t + s) • v) = T (t • v) (O (s • v))) :
    Injective (fderiv ℝ O 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let c := fun s : ℝ ↦ O (s • v)
  have hline : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa only [id, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hd : HasDerivAt c 0 0 := by
    have hd' := ho.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ v).symm
    rwa [hv] at hd'
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt c 0 t := by
    filter_upwards [hlaw v] with t h
    have h₁ : HasDerivAt (T (t • v) ∘ c) 0 0 := by
      have h' := (ht (t • v)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
        (by simp only [c, zero_smul])
      rwa [map_zero] at h'
    have h₂ : HasDerivAt (fun s ↦ c (t + s)) 0 0 := h₁.congr_of_eventuallyEq h
    have h₃ := h₂.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    simpa only [Function.comp_def, id, add_sub_cancel, one_smul] using h₃
  have h₀ : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hline.continuousAt.tendsto
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hc.and (h₀.eventually hfree))
  have ht' : (r / 2) ∈ ball (0 : ℝ) r := by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have he : c (r / 2) = c 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) r).isPreconnected
      (fun _ hs ↦ (h hs).1.differentiableAt.differentiableWithinAt)
      (fun _ hs ↦ (h hs).1.deriv) ht' (mem_ball_self hr)
  have hz : (r / 2) • v = 0 :=
    (h ht').2 (by simpa only [c, zero_smul] using he)
  exact (smul_eq_zero.mp hz).resolve_left (half_pos hr).ne'

variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

/-- Local freeness and the averaging argument give a smooth left inverse
to the orbit map on its image. In exponential coordinates, products on
a single line are represented by addition of the time parameters. -/
theorem neutral_orbit_inverse (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] (e : G ≃ₜ P) (he : e.symm 0 = 1)
    (hdiv : ContDiff ℝ ∞ (fun p : P × P ↦ e (e.symm p.1 * (e.symm p.2)⁻¹)))
    (hline : ∀ (v : P) (t s : ℝ), e.symm ((t + s) • v) = e.symm (t • v) * e.symm (s • v))
    (S : G → E → E) (hs : SmoothSlices S) (x : E) (h₁ : S 1 =ᶠ[𝓝 x] id)
    (hmul : ∀ᶠ p : G × P × E in 𝓝 (1, 0, x),
      S p.1 (S (e.symm p.2.1) p.2.2) = S (p.1 * e.symm p.2.1) p.2.2)
    (hfree : ∀ᶠ u in 𝓝 (0 : P), S (e.symm u) x = x → u = 0) :
    let O := fun u ↦ S (e.symm u) x
    ContDiffAt ℝ ∞ O 0 ∧ Injective (fderiv ℝ O 0) ∧
      ∃ K : E → P, ContDiffAt ℝ ∞ K x ∧ ∀ᶠ u in 𝓝 (0 : P), K (O u) = u := by
  let := FiniteDimensional.completeSpace ℝ P
  let O := fun u ↦ S (e.symm u) x
  have h₀ : O 0 = x := (congrArg (fun g ↦ S g x) he).trans h₁.self_of_nhds
  have h₁' : S 1 =ᶠ[𝓝 (O 0)] id := by rwa [h₀]
  have hj := smooth_local_neutral_action μ e hdiv S hs (0, x) h₁' hmul
  have ho : ContDiffAt ℝ ∞ O 0 := hj.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hod := ho.differentiableAt (by simp)
  have hi : Injective (fderiv ℝ O 0) := by
    apply injective_orbit_derivative hod (by rwa [h₀]) (fun u ↦ S (e.symm u))
      (fun u ↦ (hs.smooth _).differentiable (by simp) _)
    intro v
    have ht : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by
      have hcv : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
      simpa only [zero_smul] using hcv.tendsto 0
    have hu : Tendsto (fun t : ℝ ↦ e.symm (t • v)) (𝓝 0) (𝓝 1) := by
      simpa only [Function.comp_def, he] using (e.symm.continuous.tendsto 0).comp ht
    filter_upwards [hu.eventually hmul.curry_nhds] with t ht'
    filter_upwards [ht.eventually ht'.curry_nhds] with s hs'
    change S (e.symm ((t + s) • v)) x = _
    rw [hline]
    exact hs'.self_of_nhds.symm
  obtain ⟨L, hL⟩ := (fderiv ℝ O 0).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  have hl : LeftInverse L.toContinuousLinearMap (fderiv ℝ O 0) :=
    fun v ↦ DFunLike.congr_fun hL v
  obtain ⟨K, hk, _, hko⟩ := exists_local_leftInverse (by simp : (∞ : ℕ∞ω) ≠ 0)
    ho hod.hasFDerivAt hl
  exact ⟨ho, hi, K, by rwa [h₀] at hk, hko⟩

end SmoothDynamics.RankOne
