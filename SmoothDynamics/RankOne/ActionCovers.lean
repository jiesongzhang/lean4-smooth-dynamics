/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.VirtualCount
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth conjugacies on finite covers

A virtual comparison consists of a finite-index restriction, continuous
lifts of the two restricted actions, and a smooth conjugacy of the
lifts. We do not require the conjugacy to respect the projections. A
positive power of the original expansive element belongs to the
restriction. Projecting the conjugacy in both directions gives the
two lifted factors used in `ExpansiveAt.inequivalent_lifts`.
-/

@[expose] public section

open Function Manifold Set TopologicalSpace
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {Γ X Z Y ι : Type*} [Group Γ] {E F H G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Z] [ChartedSpace H Z]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}

/-- Conjugacy after lifting both actions to the specified spaces
and restricting to a common finite-index subgroup. -/
def ConjugateActionLifts (I : ModelWithCorners ℝ E H) (p : X → Y) (q : Z → Y)
    (α β : Γ →* Equiv.Perm Y) : Prop :=
  ∃ K : Subgroup Γ, K.FiniteIndex ∧
    ∃ (f : K →* Equiv.Perm X) (b : K →* Equiv.Perm Z) (P : X ≃ₘ⟮I, I⟯ Z),
    ∀ k : K, Continuous (f k) ∧ Continuous (b k) ∧
      Semiconj p (f k) (α k) ∧ Semiconj q (b k) (β k) ∧ Semiconj P (f k) (b k)

variable {p : X → Y} {q : Z → Y} {α β : Γ →* Equiv.Perm Y}

theorem ConjugateActionLifts.symm (h : ConjugateActionLifts I p q α β) :
    ConjugateActionLifts I q p β α := by
  obtain ⟨K, hK, f, b, P, hP⟩ := h
  refine ⟨K, hK, b, f, P.symm, fun k => ?_⟩
  obtain ⟨hf, hb, hp, hq, he⟩ := hP k
  exact ⟨hb, hf, hq, hp, he.inverse_left P.symm_apply_apply P.apply_symm_apply⟩

variable [MetricSpace Y] [ChartedSpace G Y]

/-- The target projection suffices to obtain a factor on the source
cover, without any lift of the original marking. -/
theorem ConjugateActionLifts.factor (h : ConjugateActionLifts I p q α β)
    (hq : IsLocalDiffeomorph I J ∞ q) (hs : Surjective q) (a : Γ) :
    LiftedFactor I J p (α a) (β a) := by
  obtain ⟨K, hK, f, b, P, hP⟩ := h
  obtain ⟨n, hn, _, ha⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.finiteIndex_iff.mp hK) a
  let k : K := ⟨a ^ n, ha⟩
  obtain ⟨hf, _, hp, hb, he⟩ := hP k
  refine ⟨n, hn, f k, hf, ?_, q ∘ P, ?_, hs.comp P.surjective,
    hq.contMDiff.comp P.contMDiff, ?_⟩
  · rw [← map_pow]
    exact hp
  · rw [← map_pow]
    exact hb.comp_left he
  · intro u hu y
    obtain ⟨z, rfl⟩ := hs y
    have huq : ContMDiff I J ∞ (u ∘ q) := by
      simpa only [comp_def, Diffeomorph.apply_symm_apply] using hu.comp P.symm.contMDiff
    have hz := hq z
    exact ((huq _).comp _ hz.contMDiffAt_localInverse).congr_of_eventuallyEq
      (hz.localInverse_eventuallyEq_right.fun_comp u).symm

/-- A local diffeomorphism from a compact manifold has finite fibers. -/
theorem finite_fibers [CompactSpace X] (hp : IsLocalDiffeomorph I J ∞ p) (y : Y) :
    (p ⁻¹' {y}).Finite := by
  apply (isClosed_singleton.preimage hp.contMDiff.continuous).isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨U, ho, hU, hi⟩ := hp.isLocalHomeomorph.isLocallyInjective x
  refine ⟨U, ho, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hU, hx⟩, fun z hz => ?_⟩⟩
  exact hi hz.1 hU ((show p z = y from hz.2).trans (show p x = y from hx).symm)

variable {κ : Type*} [Countable κ] {M : κ → Type*} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace H (M k)] [∀ k, CompactSpace (M k)] [∀ k, T2Space (M k)]
    [∀ k, ConnectedSpace (M k)] [∀ k, SecondCountableTopology (M k)]
    [CompactSpace Y] [SecondCountableTopology Y]

/-- The same number of parameters survive all comparisons on the listed
connected finite covers, with arbitrary finite-index restrictions and
arbitrary continuous lifts. -/
theorem ExpansiveAt.inequivalent_action_lifts [Uncountable ι]
    {g : Equiv.Perm Y} {ε : ℝ} (he : ExpansiveAt g ε) (hg : Continuous g)
    {π : ∀ k, M k → Y} (hp : ∀ k, IsLocalDiffeomorph I J ∞ (π k))
    (hs : ∀ k, Surjective (π k))
    (β : ι → Γ →* Equiv.Perm Y) (a : Γ) (h : ι → Y ≃ₜ Y)
    (hc : ∀ t, Semiconj (h t) g (β t a))
    (hn : ∀ t s, ContMDiff J J ∞ (h t ∘ (h s).symm) → t = s) :
    ∃ u : ι → ι, Injective u ∧ ∀ i j k l,
      ConjugateActionLifts I (π k) (π l) (β (u i)) (β (u j)) → i = j := by
  obtain ⟨u, hi, hu⟩ := he.inequivalent_lifts hg I π
    (fun k => (hp k).isLocalHomeomorph.isLocallyInjective) (fun k => finite_fibers (hp k))
    (fun t => β t a) h hc hn
  exact ⟨u, hi, fun i j k l h' =>
    hu i j k l (h'.factor (hp l) (hs l) a) (h'.symm.factor (hp k) (hs k) a)⟩

end SmoothDynamics.RankOne
