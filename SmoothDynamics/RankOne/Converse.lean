/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Expansivity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Expansivity rules out unit-modulus eigenvalues

The map from the real Lie algebra to the manifold in the application is
the exponential followed by the quotient and the marking. Only its germ
at the origin and the equivariance identity are used. In particular no
smoothness of the marking, and no diagonalizability, are needed.
-/

@[expose] public section

open Filter Function Metric
open scoped Topology TensorProduct

namespace SmoothDynamics.RankOne

variable {X : Type*} [MetricSpace X] {g : Equiv.Perm X} {ε : ℝ}

private theorem dist_orbits {f : ℂ → ℂ} (hf : ∀ z, ‖f z‖ = ‖z‖)
    {p : ℂ → X} (hp : Semiconj p f g) {δ : ℝ}
    (h : ∀ z, ‖z‖ < δ → dist (p z) (p 0) < ε) (h0 : f 0 = 0)
    (z : ℂ) (hz : ‖z‖ < δ) (n : ℕ) : dist (g^[n] (p z)) (g^[n] (p 0)) < ε := by
  have hn : ‖f^[n] z‖ = ‖z‖ :=
    congrFun (iterate_invariant (f := f) (g := fun w : ℂ ↦ ‖w‖) (funext hf) n) z
  rw [← hp.iterate_right n z, ← hp.iterate_right n 0, iterate_fixed h0 n]
  exact h _ (hn.trans_lt hz)

/-- A continuous-at-zero map intertwining a rotation with an expansive
map is locally constant at zero. -/
theorem ExpansiveAt.rotation {p : ℂ → X} {μ : ℂ} (he : ExpansiveAt g ε)
    (hμ : ‖μ‖ = 1) (hp : ContinuousAt p 0) (h : ∀ z, p (μ * z) = g (p z)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), p z = p 0 := by
  have hne : μ ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hμ
    exact zero_ne_one hμ
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp hp ε he.1
  have hclose : ∀ z, ‖z‖ < δ → dist (p z) (p 0) < ε := by
    intro z hz
    exact hδ (by rwa [dist_zero_right])
  have hinv : ∀ z, p (μ⁻¹ * z) = g.symm (p z) := by
    intro z
    apply g.injective
    rw [← h (μ⁻¹ * z), mul_inv_cancel_left₀ hne, g.apply_symm_apply]
  filter_upwards [ball_mem_nhds (0 : ℂ) hd] with z hz
  rw [mem_ball, dist_zero_right] at hz
  exact he.2 _ _
    (dist_orbits (p := p) (g := g) (f := fun w ↦ μ * w)
      (fun _ ↦ by rw [norm_mul, hμ, one_mul]) h hclose (mul_zero _) z hz)
    (dist_orbits (p := p) (g := g.symm) (f := fun w ↦ μ⁻¹ * w)
      (fun _ ↦ by rw [norm_mul, norm_inv, hμ, inv_one, one_mul]) hinv hclose (mul_zero _) z hz)

section Components

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Extend a real coordinate functional on the scalars to the whole
complexification. No norm on the tensor product is involved. -/
noncomputable def component (l : ℂ →ₗ[ℝ] ℝ) : ℂ ⊗[ℝ] E →ₗ[ℝ] E :=
  (TensorProduct.lid ℝ E).toLinearMap.comp (l.rTensor E)

theorem component_tmul (l : ℂ →ₗ[ℝ] ℝ) (w : ℂ) (x : E) :
    component l (w ⊗ₜ[ℝ] x) = l w • x :=
  rfl

theorem component_baseChange (l : ℂ →ₗ[ℝ] ℝ) (B : Module.End ℝ E) (v : ℂ ⊗[ℝ] E) :
    component l (B.baseChange ℂ v) = B (component l v) := by
  induction v using TensorProduct.inductionOn with
  | tmul w x => rw [LinearMap.baseChange_tmul, component_tmul, component_tmul, map_smul]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem component_reconstruction (v : ℂ ⊗[ℝ] E) :
    (1 : ℂ) ⊗ₜ[ℝ] component Complex.reLm v +
      Complex.I ⊗ₜ[ℝ] component Complex.imLm v = v := by
  induction v using TensorProduct.inductionOn with
  | tmul w x =>
    rw [component_tmul, component_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    have hw : Complex.reLm w • (1 : ℂ) + Complex.imLm w • Complex.I = w := by
      rw [Complex.real_smul, Complex.real_smul, mul_one]
      exact Complex.re_add_im w
    rw [hw]
  | add u v hu hv =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, add_add_add_comm, hu, hv]

end Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real coordinate of every eigenvector on the unit circle must
vanish. The observation map need only separate the origin locally. -/
theorem ExpansiveAt.component_zero {B : Module.End ℝ E} {ψ : E → X}
    (he : ExpansiveAt g ε) (hc : ContinuousAt ψ 0)
    (hi : ∀ᶠ w in 𝓝 (0 : E), ψ w = ψ 0 → w = 0)
    (hb : Semiconj ψ B g) {v : ℂ ⊗[ℝ] E} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (hv : B.baseChange ℂ v = μ • v)
    (l : ℂ →ₗ[ℝ] ℝ) : component l v = 0 := by
  let L : ℂ →ₗ[ℝ] E :=
    (component (E := E) l).comp ((LinearMap.toSpanSingleton ℂ (ℂ ⊗[ℝ] E) v).restrictScalars ℝ)
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa using L.continuous_of_finiteDimensional.tendsto 0
  have hr (z : ℂ) : L (μ * z) = B (L z) := by
    change component l ((μ * z) • v) = B (component l (z • v))
    rw [← component_baseChange, (B.baseChange ℂ).map_smul z v, hv, smul_smul, mul_comm μ z]
  have hp : ContinuousAt (ψ ∘ L) (0 : ℂ) := by
    have hψ : ContinuousAt ψ (L 0) := by rw [map_zero]; exact hc
    exact hψ.comp L.continuous_of_finiteDimensional.continuousAt
  have hloc : ∀ᶠ z in 𝓝 (0 : ℂ), L z = 0 := by
    have heq := he.rotation hμ hp (fun z ↦ (congrArg ψ (hr z)).trans (hb (L z)))
    filter_upwards [hL.eventually hi, heq] with z hz hz'
    change ψ (L z) = ψ (L 0) at hz'
    rw [map_zero] at hz'
    exact hz hz'
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hloc
  have hmem : (δ / 2) • (1 : ℂ) ∈ ball 0 δ := by
    rw [mem_ball, dist_zero_right, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg (half_pos hδ).le]
    exact half_lt_self hδ
  have hsmall : L ((δ / 2) • (1 : ℂ)) = 0 := hball hmem
  rw [map_smul, smul_eq_zero] at hsmall
  have hv' := hsmall.resolve_left (half_pos hδ).ne'
  change component l ((1 : ℂ) • v) = 0 at hv'
  rwa [one_smul] at hv'

/-- A real linear model of an expansive element has no complex eigenvalue
on the unit circle. -/
theorem ExpansiveAt.model_hyperbolic {B : Module.End ℝ E} {ψ : E → X}
    (he : ExpansiveAt g ε) (hc : ContinuousAt ψ 0)
    (hi : ∀ᶠ w in 𝓝 (0 : E), ψ w = ψ 0 → w = 0)
    (hb : Semiconj ψ B g) {μ : ℂ} (hμ : Module.End.HasEigenvalue (B.baseChange ℂ) μ) :
    ‖μ‖ ≠ 1 := by
  intro h
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hz := he.component_zero hc hi hb h hv.apply_eq_smul
  have hd := component_reconstruction v
  rw [hz Complex.reLm, hz Complex.imLm, TensorProduct.tmul_zero, TensorProduct.tmul_zero,
    zero_add] at hd
  exact hv.2 hd.symm

end SmoothDynamics.RankOne
