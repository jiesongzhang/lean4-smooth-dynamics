/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CharacterTransfer
public import SmoothDynamics.RankOne.VerticalMeasure
public import SmoothDynamics.RankOne.VirtualActions
import Mathlib.Analysis.Real.Cardinality

/-!
# The smooth family in the converse to Theorem B

Every nondegenerate parameter interval contains continuum many distinct
actions, pairwise smoothly inequivalent even after lifting to connected
finite covers and passing to finite-index subgroups. We also remove all
parameters virtually conjugate to the original action. This proves the
existence of arbitrarily small deformations without requiring a theorem
on the smoothness of topological centralizers.

`VerticalData.deformation_family` takes the twisted equation as analytic
input. `VerticalData.nonsmooth_transfer_of_character` constructs its two
functions from a single character and contracting orbits.
-/

@[expose] public section

open Function Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Cardinal

namespace SmoothDynamics.RankOne

universe u

private theorem interval_avoiding_countable {r s : ℝ} (hrs : r < s) {B : Set ℝ}
    (hb : B.Countable) : ∃ t : ℝ → ℝ, Injective t ∧ ∀ i, t i ∈ Ioo r s ∧ t i ∉ B := by
  have hinf : (Ioo r s).Infinite :=
    fun h => hrs.not_ge (Cardinal.Real.Ioo_countable_iff.mp h.countable)
  have hlt : #B < #(Ioo r s) := by
    rw [Cardinal.mk_Ioo_real hrs]
    exact (Cardinal.le_aleph0_iff_set_countable.mpr hb).trans_lt Cardinal.aleph0_lt_continuum
  have hc : #ℝ ≤ #(Ioo r s \ B : Set ℝ) := by
    rw [Cardinal.mk_sdiff_eq_left hinf hlt, Cardinal.mk_real, Cardinal.mk_Ioo_real hrs]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hc
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩

variable {Γ X E H : Type*} [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace X] [CompactSpace X]
    [SecondCountableTopology X] [ChartedSpace H X]

/-- Separate continuum many parameters inside the specified interval,
while avoiding all comparisons to one fixed source action. -/
theorem ExpansiveAt.parameters_in_interval
    {g : Equiv.Perm X} {ε : ℝ} (he : ExpansiveAt g ε) (hg : Continuous g)
    (α : Γ →* Equiv.Perm X) (β : ℝ → Γ →* Equiv.Perm X) (a : Γ) (h : ℝ → X ≃ₜ X)
    (hc : ∀ t, Semiconj (h t) g (β t a))
    (hn : ∀ t s, ContMDiff I I ∞ (h t ∘ (h s).symm) → t = s)
    {r s : ℝ} (hrs : r < s) :
    ∃ τ : ℝ → ℝ, Injective τ ∧ (∀ i, τ i ∈ Ioo r s) ∧
      (∀ i, ¬ VirtuallyConjugate.{u} I α (β (τ i))) ∧
      ∀ i j, VirtuallyConjugate.{u} I (β (τ i)) (β (τ j)) → i = j := by
  obtain ⟨t, ht, hu⟩ := interval_avoiding_countable hrs
    (he.countable_virtual_class.{u} hg α β a h hc hn)
  obtain ⟨w, hw, hsep⟩ := he.virtually_inequivalent.{u} hg (β ∘ t) a (h ∘ t)
    (fun i => hc (t i)) (fun i j h' => ht (hn _ _ h'))
  exact ⟨t ∘ w, ht.comp hw, fun i => (hu (w i)).1, fun i => (hu (w i)).2, hsep⟩

namespace VerticalData

variable {V Y F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SecondCountableTopology V] [AddAction V X] [ContMDiffVAdd 𝓘(ℝ, V) I ∞ V X]
    [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace Y] [ChartedSpace G Y]
    (D : VerticalData Γ X Y V)

/-- Given a continuous nonsmooth transfer with smooth twisted defect,
the explicit conjugate actions form a jointly smooth measure-preserving
family through the original action. The kernel is untouched and every
nondegenerate interval contains continuum many pairwise virtually
inequivalent members, all virtually inequivalent to the original.
The displacement hypothesis follows from `smooth_displacement` for
an immersed action graph. See `preserves_quotient` for the fixed
quotient formulas. -/
theorem deformation_family
    (hq : IsSubmersion I J ∞ D.q) (hs : Surjective D.q)
    (hrecover : ∀ u : X → V, Continuous u → ContMDiff I I ∞ (fun x => u x +ᵥ x) →
      ContMDiff I 𝓘(ℝ, V) ∞ u)
    (hρ : ∀ b, ContMDiff I I ∞ (D.ρ b))
    (hm : ∀ v : V, MeasurePreserving (fun x : X => v +ᵥ x) μ μ)
    (hμ : ∀ b, MeasurePreserving (D.ρ b) μ μ)
    {a : Γ} {ε : ℝ} (ha : ExpansiveAt (D.ρ a) ε)
    {K : Set Γ} {g : Γ} (hgen : Subgroup.closure (insert g K) = ⊤)
    (hK : ∀ b ∈ K, ∀ x, D.q (D.ρ b x) = D.q x)
    (hL : ∀ b ∈ K, ∀ v, D.L b v = v)
    {B : Y → Y} (hg : Semiconj D.q (D.ρ g) B)
    {η ψ : Y → V} (hc : Continuous η) (hn : ¬ContMDiff J 𝓘(ℝ, V) ∞ η)
    (hψ : ContMDiff J 𝓘(ℝ, V) ∞ ψ) (he : ∀ y, η (B y) - D.L g (η y) = ψ y) :
    D.perturbed η 0 = D.ρ ∧
    (∀ b, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × X => D.perturbed η p.1 b p.2)) ∧
    (∀ t b, MeasurePreserving (D.perturbed η t b) μ μ) ∧
    (∀ t b, b ∈ K → D.perturbed η t b = D.ρ b) ∧
    (∀ t x, D.perturbed η t g x = (t • ψ (D.q x)) +ᵥ D.ρ g x) ∧
    ∀ r s : ℝ, r < s → ∃ τ : ℝ → ℝ, Injective τ ∧ (∀ i, τ i ∈ Ioo r s) ∧
      (∀ i, ¬ VirtuallyConjugate.{u} I D.ρ (D.perturbed η (τ i))) ∧
      ∀ i j, VirtuallyConjugate.{u} I (D.perturbed η (τ i)) (D.perturbed η (τ j)) → i = j := by
  let _ : ContinuousVAdd V X :=
    ContMDiffVAdd.continuousVAdd (I := 𝓘(ℝ, V)) (I' := I) ∞
  obtain ⟨hsm, hfixed, hform⟩ := D.generator_formulas hq.contMDiff hρ hgen hK hL hg hψ he
  refine ⟨D.perturbed_zero η, hsm,
    D.measurePreserving_perturbed hm hq.contMDiff.continuous hc hμ, hfixed, hform,
    fun _ _ hrs => ?_⟩
  refine ha.parameters_in_interval (hρ a).continuous D.ρ (D.perturbed η) a
    (D.homeomorph η hq.contMDiff.continuous hc) (fun t => D.conjugates η t a) ?_ hrs
  intro t s h
  by_contra hne
  apply hn
  apply (smooth_iff_precomp hq hs).mpr
  have hv : ContMDiff I I ∞ (D.shift η (t - s)) := by
    rw [← funext (D.change_of_marking η s t)]
    exact h
  have hd := hrecover (fun x => (t - s) • η (D.q x))
    (continuous_const.smul (hc.comp hq.contMDiff.continuous)) hv
  have hr : ContMDiff I 𝓘(ℝ, V) ∞ (fun x => (t - s)⁻¹ • (t - s) • η (D.q x)) :=
    (contMDiff_const (I' := 𝓘(ℝ)) (c := (t - s)⁻¹)).smul hd
  simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hne), comp_def] using hr

end VerticalData

end SmoothDynamics.RankOne
