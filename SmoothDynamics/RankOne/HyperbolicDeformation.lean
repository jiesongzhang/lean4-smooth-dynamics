/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.DeformationFamily
public import SmoothDynamics.RankOne.FreeDisplacement
public import SmoothDynamics.RankOne.HyperbolicTransfer
public import SmoothDynamics.RankOne.VerticalSpectrum

/-!
# The deformation in Theorem B from the geometric data

The input is a smooth locally free vector action along the fibers of
a submersion, normalized by the original group action. The kernel fixes
the fibers' translation parameters and acts trivially on the base.
One expansive element has a fixed point. The base admits a smooth
positive-dimensional torus factor with a hyperbolic linear lift.

From these inputs the theorem constructs a continuous nonsmooth
transfer, the one-parameter family and the comparison obstruction.
No estimates on a transfer series, hyperbolicity of the vertical
representation, or choices of finite covers are assumed. The algebraic
construction of the available vertical subspace is in `VerticalCenter`.
-/

@[expose] public section

open Function Filter Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne.VerticalData

universe u w

variable {Γ X Y Z d H G W F R : Type*} [Group Γ] {V E : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace W]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {N : ModelWithCorners ℝ R W} [I.Boundaryless] [J.Boundaryless]
    [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [ChartedSpace H X]
    [IsManifold I ∞ X] [AddAction V X] [ContMDiffVAdd 𝓘(ℝ, V) I ∞ V X]
    [TopologicalSpace Y] [ChartedSpace G Y] [TopologicalSpace Z] [ChartedSpace W Z]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [Fintype d] [Nonempty d] (D : VerticalData Γ X Y V)

/-- An invisible deformation with continuum many smooth virtual classes
in every nondegenerate parameter interval. The assertion for `Q` applies
to each quotient on which all vertical translations act trivially. -/
theorem hyperbolic_deformation
    (hq : IsSubmersion I J ∞ D.q) (hs : Surjective D.q)
    (hfree : ∀ x : X, ∀ᶠ v : V in 𝓝 0, v +ᵥ x = x → v = 0)
    (hρ : ∀ b, ContMDiff I I ∞ (D.ρ b))
    (hm : ∀ v : V, MeasurePreserving (fun x : X => v +ᵥ x) μ μ)
    (hμ : ∀ b, MeasurePreserving (D.ρ b) μ μ)
    {a : Γ} {ε : ℝ} (ha : ExpansiveAt (D.ρ a) ε) {x : X} (hx : D.ρ a x = x)
    {K : Set Γ} {g : Γ} (hgen : Subgroup.closure (insert g K) = ⊤)
    (hK : ∀ b ∈ K, ∀ x, D.q (D.ρ b x) = D.q x)
    (hL : ∀ b ∈ K, ∀ v, D.L b v = v)
    {B : Y ≃ₜ Y} (hg : Semiconj D.q (D.ρ g) B)
    {u : Y → Z} {A : Z ≃ₜ Z} (hu : IsSubmersion J N ∞ u)
    (hu' : Surjective u) (hB : Semiconj u B A)
    {p : (d → ℝ) → Z} (hp : IsSubmersion 𝓘(ℝ, d → ℝ) N ∞ p) (hsurj : Surjective p)
    (hlat : ∀ x y, p x = p y ↔ ∀ i, ∃ z : ℤ, x i - y i = z)
    {T : (d → ℝ) ≃L[ℝ] (d → ℝ)} (hT : Semiconj p T A)
    (hgap : OffUnitCircle T.toLinearEquiv.toLinearMap) :
    ∃ η ψ : Y → V, Continuous η ∧ ¬ ContMDiff J 𝓘(ℝ, V) ∞ η ∧
      ContMDiff J 𝓘(ℝ, V) ∞ ψ ∧ (∀ y, η (B y) - D.L g (η y) = ψ y) ∧
      (∀ t, ∃ h : X ≃ₜ X, ∀ b, Semiconj h (D.ρ b) (D.perturbed η t b)) ∧
      (∀ (U : Type w) (Q : X → U), (∀ (v : V) x, Q (v +ᵥ x) = Q x) →
        ∀ t b x, Q (D.perturbed η t b x) = Q (D.ρ b x)) ∧
      D.perturbed η 0 = D.ρ ∧
      (∀ b, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × X => D.perturbed η p.1 b p.2)) ∧
      (∀ t b, MeasurePreserving (D.perturbed η t b) μ μ) ∧
      (∀ t b, b ∈ K → D.perturbed η t b = D.ρ b) ∧
      (∀ t x, D.perturbed η t g x = (t • ψ (D.q x)) +ᵥ D.ρ g x) ∧
      ∀ r s : ℝ, r < s → ∃ τ : ℝ → ℝ, Injective τ ∧ (∀ i, τ i ∈ Ioo r s) ∧
        (∀ i, ¬ VirtuallyConjugate.{u} I D.ρ (D.perturbed η (τ i))) ∧
        ∀ i j, VirtuallyConjugate.{u} I (D.perturbed η (τ i)) (D.perturbed η (τ j)) →
          i = j := by
  let _ : ContinuousVAdd V X :=
    ContMDiffVAdd.continuousVAdd (I := 𝓘(ℝ, V)) (I' := I) ∞
  have hsm : ContMDiff J J ∞ B := by
    apply (smooth_iff_precomp hq hs).mpr
    rw [show B ∘ D.q = D.q ∘ D.ρ g from funext fun z => (hg z).symm]
    exact hq.contMDiff.comp (hρ g)
  have hvert := D.offUnitCircle ha hx (hfree x) hgen hL
  obtain ⟨η, ψ, hc, hn, hψ, he⟩ :=
    D.hyperbolic_transfer hsm hvert hu hu' hB hp hsurj hlat hT hgap
  refine ⟨η, ψ, hc, hn, hψ, he,
    fun t => ⟨D.homeomorph η hq.contMDiff.continuous hc t, D.conjugates η t⟩,
    fun _ Q hv => D.preserves_quotient η Q hv, ?_⟩
  exact D.deformation_family hq hs (fun _ => smooth_displacement_of_locally_free hfree)
    hρ hm hμ ha hgen hK hL hg hc hn hψ he

end SmoothDynamics.RankOne.VerticalData
