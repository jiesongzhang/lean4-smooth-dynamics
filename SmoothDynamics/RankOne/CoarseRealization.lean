/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseFullReturn
public import SmoothDynamics.RankOne.CoarseIntrinsic
public import SmoothDynamics.RankOne.CoarsePeriodic
public import SmoothDynamics.RankOne.CoarseModelChamber

/-!
# A marked lattice realization

The only smooth operations required of the model here are linearity
in exponential coordinates and smooth logarithmic multiplication.
Each full stable space gives one summand of the chamber criterion.
-/

@[expose] public section

open Bundle Function Metric Filter Topology Set Multiplicative
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

open HomogeneousSpace

variable {k : ℕ} {U G M E H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    [AddAction (Fin k → ℤ) M] {Λ : Subgroup G}

/-- A topological marking and a linear model on the original lattice. -/
structure Realization (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M]
    [ChartedSpace H M] (k : ℕ) [AddAction (Fin k → ℤ) M] (Λ : Subgroup G)
    (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] where
  α : (Fin k → ℤ) → M ≃ₘ⟮I, I⟯ M
  act : ∀ a x, α a x = a +ᵥ x
  A : Multiplicative (Fin k → ℤ) →* (U ≃L[ℝ] U)
  ρ : (Fin k → ℤ) → G ≃* G
  lattice : ∀ a y, y ∈ Λ → ρ a y ∈ Λ
  m : (G ⧸ Λ) ≃ₜ M
  marked : ∀ a y, m (QuotientGroup.mk (ρ a y)) = α a (m (QuotientGroup.mk y))
  expY : U ≃ₜ G
  zero : expY 0 = 1
  inv : ∀ v, expY (-v) = (expY v)⁻¹
  product : ContDiff ℝ ∞ (fun z : U × U ↦ expY.symm (expY z.1 * expY z.2))
  linear : ∀ a, Semiconj expY (A (ofAdd a)) (ρ a)

namespace Realization

variable (R : Realization I M k Λ U)

theorem continuous_model (a : Fin k → ℤ) : Continuous (R.ρ a : G → G) := by
  have h : (R.ρ a : G → G) = R.expY ∘ R.A (ofAdd a) ∘ R.expY.symm := by
    funext y
    simp only [comp_apply, R.linear a _, Homeomorph.apply_symm_apply]
  rw [h]
  exact R.expY.continuous.comp ((R.A (ofAdd a)).continuous.comp R.expY.symm.continuous)

variable [DiscreteTopology Λ] [CompactSpace M]

/-- The period condition for every lattice direction is automatic. -/
theorem dense [IsTopologicalGroup G] {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [T2Space L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]
    [FiniteDimensional ℝ L] [LieModule.IsNilpotent L L] (l : L ≃ₜ G)
    (D : RightTranslations.ExponentialLaws l) (P : RightTranslations.ProductCongruence l)
    (a : Fin k → ℤ) : Dense (periodicPts (R.α a).toEquiv) := by
  let : CompactSpace (G ⧸ Λ) := R.m.symm.surjective.compactSpace R.m.symm.continuous
  exact dense_periodic_of_marking l D P Λ R.m (R.α a).toEquiv.injective
    (R.ρ a).toMonoidHom (R.lattice a) (R.marked a)

variable [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {a : Fin k → ℤ}

/-- No spectral assumptions are needed for the initial Anosov directions. -/
theorem hyperbolic (ha : IsAnosov I (R.α a)) :
    ModelHyperbolic (R.A (ofAdd a)).toLinearEquiv.toLinearMap := by
  let ψ := R.m ∘ QuotientGroup.mk ∘ R.expY
  have hc : ContinuousAt ψ 0 :=
    (R.m.continuous.comp (QuotientGroup.continuous_mk.comp R.expY.continuous)).continuousAt
  have hi : ∀ᶠ w in 𝓝 (0 : U), ψ w = ψ 0 → w = 0 := by
    filter_upwards [quotient_separates_zero Λ R.expY R.zero] with w h
    exact fun hw ↦ h (R.m.injective hw)
  have hb : Semiconj ψ (R.A (ofAdd a)).toLinearEquiv.toLinearMap (R.α a).toEquiv := by
    intro z
    change R.m (QuotientGroup.mk (R.expY (R.A (ofAdd a) z))) = _
    rw [R.linear a z]
    exact R.marked a _
  exact fun _ hμ ↦ ha.model_hyperbolic hc hi hb hμ

variable [IsTopologicalGroup G] [FiniteDimensional ℝ U] {W J : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    {e : M → W} {p : M → J → M}

/-- A contracting invariant subspace accounting for the entire stable
set yields a marked summand in the original leaf coordinates. -/
theorem summand (ha : IsAnosov I (R.α a))
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hj : Injective e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (P : StableAtlas (R.α a).toEquiv p) (hp : ObservedLeaves (fun x ↦ e ∘ p x))
    (V : Submodule ℝ U) (C : Multiplicative (Fin k → ℤ) →* (V ≃L[ℝ] V))
    (hc : ∀ b, Semiconj V.subtype (C b) (R.A b))
    (hs : gelfandRadius (C (ofAdd a)).toContinuousLinearMap < 1)
    (hfull : ∀ x, x ∈ V ↔ Tendsto (fun n : ℕ ↦ (R.A (ofAdd a))^[n] x) atTop (𝓝 0)) :
    ∃ S : Summand p V k, S.A = C ∧ ∃ ε, ExpansiveAt (R.α S.a).toEquiv ε := by
  let q := fun x (z : V) ↦ (markedTranslations Λ R.m).act (R.expY z) x
  have Q : StableAtlas (R.α a).toEquiv q :=
    StableAtlas.of_marking Λ R.m (R.α a).toEquiv.injective (R.ρ a) (R.continuous_model a)
      (R.marked a) R.expY R.zero (R.linear a) (i := fun z : V ↦ (z : U))
      IsEmbedding.subtypeVal rfl (hc (ofAdd a)) hs (fun v hv ↦ ⟨⟨v, (hfull v).mpr hv⟩, rfl⟩)
  obtain ⟨K, hK⟩ := intrinsic_marking ha he hj hi P hp Λ R.m R.expY R.zero R.inv R.product
    (R.A (ofAdd a)) (R.ρ a) (R.linear a) (R.marked a) (i := V.subtypeL) (Q := q)
    Subtype.val_injective (fun _ _ ↦ rfl) Q
  refine summand_of_acts R.α R.act ha he hi P hp K C hs ?_
  intro b x z
  rw [hK, hK]
  change b +ᵥ q x z = q (b +ᵥ x) (C (ofAdd b) z)
  rw [← R.act, ← R.act]
  have hh : (C (ofAdd b) z : U) = R.A (ofAdd b) z := hc (ofAdd b) z
  unfold q
  rw [hh, R.linear b z]
  exact marked_orbit_action (F := R.α b) Λ R.m (R.ρ b) (R.marked b) _ _

end Realization

end SmoothDynamics.RankOne.Coarse
