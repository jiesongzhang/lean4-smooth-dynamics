/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.DeformationCount
public import SmoothDynamics.RankOne.DeformationSeries
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# A smooth deformation with no smooth change of marking

The analytic input consists of a continuous transfer with a smooth
twisted defect. We first construct such a transfer by the sine series
in Section 6, on a manifold with a smooth lift of the phase coordinates.
Only the phases need to be periodic along the lift.

The geometric argument works for *any* such transfer. It gives smooth
actions through the original one, two explicit generator formulas and
a family of smoothly inequivalent actions on an arbitrary uncountable
set of parameters. In particular one may restrict the parameters to
any nondegenerate interval. All quotients on which the translations
are trivial remain unchanged by `VerticalData.preserves_quotient`.
-/

@[expose] public section

open Function Manifold TopologicalSpace
open scoped ContDiff

namespace SmoothDynamics.RankOne.VerticalData

variable {Γ X Y V : Type*} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddAction V X] (D : VerticalData Γ X Y V)
    {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace Y] [ChartedSpace G Y]

/-- Produce a continuous, nonsmooth solution of the twisted equation
with smooth right hand side. The growth hypotheses are on the frequencies
of the phases and the amplitudes come from a summable linear orbit. -/
theorem nonsmooth_transfer [CompleteSpace V] {g : Γ} {B : Y → Y}
    {v : ℕ → V} (hs : Summable fun n => ‖v n‖) (hv₀ : v 0 ≠ 0)
    (hv : ∀ n, v (n + 1) = D.L g (v n))
    {φ : ℕ → Y → ℝ} (hc : ∀ n, Continuous (φ n)) (hφ : ∀ n y, |φ n y| ≤ 1)
    (hB : ∀ n y, φ (n + 1) (B y) = φ n y) (h₀ : ContMDiff J 𝓘(ℝ) ∞ (φ 0))
    {p : E → Y} (hp : ContMDiff 𝓘(ℝ, E) J ∞ p)
    {ξ : ℕ → E →L[ℝ] ℝ} (hl : ∀ i x, φ (i + 1) (p x) = Real.sin (ξ i x))
    (hsep : ∀ i j, j ≠ i → ∃ b, ξ i b = 0 ∧ ξ j b ≠ 0)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hg : ∀ i : ℕ, 1 ≤ C * δ ^ i * ‖ξ i‖)
    {s : Set E} (hcompact : IsCompact s)
    (hper : ∀ x, ∃ a : E, x + a ∈ s ∧ ∀ i y, φ (i + 1) (p (y + a)) = φ (i + 1) (p y)) :
    ∃ η ψ : Y → V, Continuous η ∧ ¬ContMDiff J 𝓘(ℝ, V) ∞ η ∧
      ContMDiff J 𝓘(ℝ, V) ∞ ψ ∧ ∀ y, η (B y) - D.L g (η y) = ψ y := by
  refine ⟨transferSeries v φ, fun y => φ 0 y • v 0, transferSeries.continuous hs hc hφ, ?_,
    h₀.smul contMDiff_const, transferSeries.equation hs hv hφ hB⟩
  intro h
  have hinv : LeftInverse (D.L g⁻¹) (D.L g) := fun x => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  exact transferSeries.not_smooth_lift hs hv₀ hv _ hinv hl hsep hC hδ hδ₁ hg hcompact hper
    (contMDiff_iff_contDiff.mp (h.comp hp))

/-- Joint smoothness and exact formulas on the generators use only
the twisted equation and the smoothness of its right hand side. -/
theorem generator_formulas [TopologicalSpace X] [ChartedSpace H X]
    [ContMDiffVAdd 𝓘(ℝ, V) I ∞ V X] (hq : ContMDiff I J ∞ D.q)
    (hρ : ∀ b, ContMDiff I I ∞ (D.ρ b))
    {K : Set Γ} {g : Γ} (hgen : Subgroup.closure (insert g K) = ⊤)
    (hK : ∀ b ∈ K, ∀ x, D.q (D.ρ b x) = D.q x)
    (hL : ∀ b ∈ K, ∀ v, D.L b v = v)
    {B : Y → Y} (hg : Semiconj D.q (D.ρ g) B)
    {η ψ : Y → V} (hψ : ContMDiff J 𝓘(ℝ, V) ∞ ψ) (he : ∀ y, η (B y) - D.L g (η y) = ψ y) :
    (∀ b, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × X => D.perturbed η p.1 b p.2)) ∧
    (∀ t b, b ∈ K → D.perturbed η t b = D.ρ b) ∧
    (∀ t x, D.perturbed η t g x = (t • ψ (D.q x)) +ᵥ D.ρ g x) := by
  have hd := D.defect_of_equation η hg he
  refine ⟨D.smooth_perturbed η hgen hρ ?_, fun t b hb => D.unchanged η (hK b hb) (hL b hb) t,
    fun t x => ?_⟩
  · intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · rw [hd]
      exact hψ.comp hq
    · have hz : D.defect η b = fun _ => 0 := by
        funext x
        rw [defect, hK b hb, hL b hb, sub_self]
      rw [hz]
      exact contMDiff_const
  · rw [D.perturbed_apply, hd, comp_apply]

variable [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [ChartedSpace H X]
    [I.Boundaryless]

/-- The deformation in the converse to Theorem B. The smoothness assertion
is joint in parameter and point, and the final assertion separates even
the single maps at the expansive element, allowing arbitrary smooth
conjugacies. The parameter map `τ` can have arbitrarily small range. -/
theorem deformation [ContMDiffVAdd 𝓘(ℝ, V) I ∞ V X]
    (hq : IsSubmersion I J ∞ D.q) (hs : Surjective D.q)
    (hgraph : IsImmersion (𝓘(ℝ, V).prod I) (I.prod I) ∞
      (fun p : V × X => (p.2, p.1 +ᵥ p.2)))
    (hρ : ∀ b, ContMDiff I I ∞ (D.ρ b))
    {a : Γ} {ε : ℝ} (ha : ExpansiveAt (D.ρ a) ε)
    {K : Set Γ} {g : Γ} (hgen : Subgroup.closure (insert g K) = ⊤)
    (hK : ∀ b ∈ K, ∀ x, D.q (D.ρ b x) = D.q x)
    (hL : ∀ b ∈ K, ∀ v, D.L b v = v)
    {B : Y → Y} (hg : Semiconj D.q (D.ρ g) B)
    {η ψ : Y → V} (hc : Continuous η) (hn : ¬ContMDiff J 𝓘(ℝ, V) ∞ η)
    (hψ : ContMDiff J 𝓘(ℝ, V) ∞ ψ) (he : ∀ y, η (B y) - D.L g (η y) = ψ y)
    {ι : Type*} [Uncountable ι] {τ : ι → ℝ} (hτ : Injective τ) :
    (∀ b, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × X => D.perturbed η p.1 b p.2)) ∧
    (∀ t b, b ∈ K → D.perturbed η t b = D.ρ b) ∧
    (∀ t x, D.perturbed η t g x = (t • ψ (D.q x)) +ᵥ D.ρ g x) ∧
    ∃ u : ι → ι, ∀ i j, (∃ P : X ≃ₘ⟮I, I⟯ X, Semiconj P (D.perturbed η (τ (u i)) a)
      (D.perturbed η (τ (u j)) a)) → i = j := by
  obtain ⟨hsm, hfixed, hform⟩ := D.generator_formulas hq.contMDiff hρ hgen hK hL hg hψ he
  refine ⟨hsm, hfixed, hform, ?_⟩
  · let _ : ContinuousVAdd V X :=
      ContMDiffVAdd.continuousVAdd (I := 𝓘(ℝ, V)) (I' := I) ∞
    refine ha.inequivalent_parameters (J := I) (fun i => D.perturbed η (τ i) a)
      (fun i => D.homeomorph η hq.contMDiff.continuous hc (τ i))
      (fun i => D.conjugates η (τ i) a) ?_
    intro i j h
    by_contra hij
    apply hn
    apply D.smooth_transfer_of_smooth_shift η hq hs hgraph hc (sub_ne_zero.mpr (hτ.ne hij))
    rw [← funext (D.change_of_marking η (τ j) (τ i))]
    exact h

end SmoothDynamics.RankOne.VerticalData
