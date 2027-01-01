/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PolynomialExtension

/-!
# Ruling out moving cosets in the polynomial extension lemma

This file isolates the geometric inputs from §5. They are the control
of polynomial directions on a subgroup and the rescaling of any moving
coset to a limiting curve outside that subgroup. Return interpolation
forces all observations of this curve to be polynomial. Translation then
contradicts the characterization of the subgroup.

The observations may take values in different vector spaces, with different
returns and degree bounds. No normality of the subgroup is required.
-/

@[expose] public section

open Filter Function
open scoped Topology

namespace SmoothDynamics.RankOne

variable {N : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ → N → N} {q : ℝ} {f : N → E} {R : E ≃ₗ[ℝ] E}

/-- Iterate a single return identity at all integer multiples, in both directions. -/
theorem integer_return_covariance (h₀ : ∀ z, U 0 z = z)
    (hmul : ∀ s t z, U (s + t) z = U s (U t z)) (hR : ∀ z, f (U q z) = R (f z))
    (j : ℤ) (z : N) : f (U (q * j) z) = (R ^ j) (f z) := by
  have ha (k : ℤ) : f (U (q * (k + 1 : ℤ)) z) = R (f (U (q * k) z)) := by
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, add_comm, hmul, hR]
  have hb (k : ℤ) : (R ^ (k + 1)) (f z) = R ((R ^ k) (f z)) := by
    rw [add_comm, zpow_add, zpow_one]
    rfl
  induction j using Int.induction_on with
  | zero => simp [h₀]
  | succ i hi => rw [ha, hb, hi]
  | pred i hi =>
    apply R.injective
    rw [← ha, ← hb, sub_add_cancel]
    exact hi

variable [Group N] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {L : Subgroup N} {log : N → A}

/-- Uniform polynomiality along the subgroup. The bound may depend on
the logarithmic degree of the curve but not the coset representative. -/
def PolynomialAlong (log : N → A) (L : Subgroup N) (f : N → E) : Prop :=
  ∀ d, ∃ D, ∀ (z : N) (γ : ℝ → N), (∀ t, γ t ∈ L) → PolynomialCurve d (log ∘ γ) →
    PolynomialCurve D (fun t ↦ f (z * γ t))

variable [TopologicalSpace N] {τ : ℝ → N}

/-- The corrected moving representatives at the return times converge
to `τ` in the rescaled parameter. The right corrections are measured
before applying the return, so their values lie in the fixed subgroup. -/
def CosetRescaling (U : ℝ → N → N) (log : N → A) (L : Subgroup N)
    (τ : ℝ → N) (q : ℝ) : Prop :=
  ∃ (z : ℕ → N) (c : ℕ → ℝ → N) (d : ℕ),
    (∀ n t, c n t ∈ L) ∧ (∀ n, PolynomialCurve d (log ∘ c n)) ∧
    ∀ (j : ℕ → ℤ) (t : ℝ), Tendsto (fun n ↦ returnMesh n (j n)) atTop (𝓝 t) →
      Tendsto (fun n ↦ U (q * j n) (z n * c n (j n))) atTop (𝓝 (τ t))

/-- Interpolate one observation of the escaping curve, with its own
return time. Only the corrected representatives need to converge. -/
theorem polynomial_rescaled_observation [FiniteDimensional ℝ E] (h₀ : ∀ z, U 0 z = z)
    (hmul : ∀ s t z, U (s + t) z = U s (U t z)) (hR : ∀ z, f (U q z) = R (f z))
    (hf : Continuous f) (hp : PolynomialAlong log L f)
    (hlim : CosetRescaling U log L τ q) : ∃ d, PolynomialCurve d (f ∘ τ) := by
  obtain ⟨z, c, d, hc, hd, ht⟩ := hlim
  obtain ⟨D, hD⟩ := hp d
  let a := fun (n : ℕ) (t : ℝ) ↦ f (z n * c n t)
  have ha (n : ℕ) : PolynomialCurve D (a n) := hD _ _ (hc n) (hd n)
  refine ⟨D + Module.finrank ℝ E, (polynomial_of_twisted_returns R a ha ?_).2⟩
  intro j t hj
  have h := (hf.tendsto _).comp (ht j t hj)
  simpa only [comp_def, integer_return_covariance h₀ hmul hR, a] using h

variable {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    {F : ∀ i, N → V i} {B : ∀ i, V i ≃ₗ[ℝ] V i} {r : ι → ℝ}

/-- The geometric rescaling step must produce a common polynomial
curve outside the subgroup, with corrected representatives for each
positive mesh spacing. -/
def MovingCosetEscape (U : ℝ → N → N) (log : N → A) (L : Subgroup N) : Prop :=
  ∀ z t, z⁻¹ * U t z ∉ L → ∃ τ : ℝ → N, τ 0 = 1 ∧
    (∃ k, PolynomialCurve k (log ∘ τ)) ∧ (∃ s, τ s ∉ L) ∧
    ∀ q : ℝ, 0 < q → CosetRescaling U log L τ q

/-- Interpolation and the translation property rule out a moving coset. -/
theorem stationary_cosets (h₀ : ∀ z, U 0 z = z)
    (hmul : ∀ s t z, U (s + t) z = U s (U t z)) (hr : ∀ i, 0 < r i)
    (hB : ∀ i z, F i (U (r i) z) = B i (F i z))
    (hF : ∀ i, Continuous (F i)) (hp : ∀ i, PolynomialAlong log L (F i))
    (htranslate : ∀ γ : ℝ → N, γ 0 = 1 → (∃ k, PolynomialCurve k (log ∘ γ)) →
      (∀ i, ∃ d, PolynomialCurve d (F i ∘ γ)) →
      ∀ i z, ∃ d, PolynomialCurve d (fun t ↦ F i (z * γ t)))
    (hdetect : ∀ γ : ℝ → N, γ 0 = 1 → (∃ k, PolynomialCurve k (log ∘ γ)) →
      (∀ i z, ∃ d, PolynomialCurve d (fun t ↦ F i (z * γ t))) → ∀ t, γ t ∈ L)
    (hescape : MovingCosetEscape U log L) : ∀ z t, z⁻¹ * U t z ∈ L := by
  intro z t
  by_contra hout
  obtain ⟨γ, hg, hpoly, ⟨s, hs⟩, hlim⟩ := hescape z t hout
  apply hs
  refine hdetect γ hg hpoly (htranslate γ hg hpoly ?_) s
  exact fun i ↦ polynomial_rescaled_observation h₀ hmul (hB i) (hF i) (hp i) (hlim _ (hr i))

omit [TopologicalSpace N] in
/-- After applying `stationary_cosets`, it suffices to know polynomiality
of the displacement in logarithmic coordinates. -/
theorem polynomial_extension_of_cosets [FiniteDimensional ℝ E] (h₀ : ∀ z, U 0 z = z)
    (hmul : ∀ s t z, U (s + t) z = U s (U t z)) (hq : q ≠ 0)
    (hR : ∀ z, f (U q z) = R (f z))
    (hp : PolynomialAlong log L f) (hfixed : ∀ z t, z⁻¹ * U t z ∈ L)
    (hd : ∀ z, ∃ k, PolynomialCurve k (fun t ↦ log (z⁻¹ * U t z))) :
    IsNilpotent (R.toLinearMap.restrict (return_span_invariant (R := R.toLinearMap) hR) - 1) ∧
      ∀ z t, f (U t z) = unipotentPower R.toLinearMap (t / q) (f z) := by
  refine polynomial_orbit_extension h₀ hmul hq (R := R.toLinearMap) hR ?_
  intro z
  obtain ⟨k, hk⟩ := hd z
  obtain ⟨D, hD⟩ := hp k
  refine ⟨D, ?_⟩
  simpa only [mul_inv_cancel_left] using hD z (fun t ↦ z⁻¹ * U t z) (hfixed z) hk

end SmoothDynamics.RankOne
