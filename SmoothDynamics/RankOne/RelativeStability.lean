/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ChartExpansive
public import SmoothDynamics.RankOne.Perturbation
public import SmoothDynamics.RankOne.RelativeRigidity

/-!
# Stability relative to a finite collection of quotients

The homeomorphism of one element is constructed in adapted product
charts. Expansivity promotes it to a simultaneous conjugacy and
forces preservation of each quotient. For smoothness one then uses
the wall comparison with identity base maps.
-/

@[expose] public section

open Metric Set Filter Function Topology Manifold
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {X T S V : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace T]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p : X → S × V → X} {A : BlockModel S V} {F : T → X ≃ₜ X} {t₀ : T}

variable {Γ κ : Type*} [CommGroup Γ] [Finite κ] {α : T → Γ →* Equiv.Perm X}
    {a : Γ} {G : Finset Γ}

private theorem generator_control
    (h : ∀ s ∈ G, ∀ x, ContinuousAt (fun z : X × T ↦ α z.2 s z.1) (x, t₀))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 t₀, ∀ s ∈ G, ∀ x, dist (α t s x) (α t₀ s x) < δ := by
  apply (eventually_all_finite G.finite_toSet).mpr
  intro s hs
  apply compact_fiber_eventually
  intro x
  have hc : ContinuousAt (fun z : X × T ↦ α t₀ s z.1) (x, t₀) :=
    (h s hs x).comp (x := (x, t₀)) (f := fun z : X × T ↦ (z.1, t₀))
      (continuousAt_fst.prodMk continuousAt_const)
  exact ((h s hs x).dist hc).eventually (gt_mem_nhds (by simpa using hδ))

variable {Y : κ → Type*} [∀ k, MetricSpace (Y k)] {q : ∀ k, X → Y k}
    {b : ∀ k, Equiv.Perm (Y k)}

/-- Topological stability of the action and simultaneous preservation
of the given projections. A perturbation only has to preserve the
projected dynamics of the distinguished element. -/
theorem HyperbolicCharts.relative_stability (C : HyperbolicCharts p A F t₀)
    (hF : ∀ t, (F t).toEquiv = α t a)
    (hG : Subgroup.closure (G : Set Γ) = ⊤)
    (h : ∀ s ∈ G, ∀ x, ContinuousAt (fun z : X × T ↦ α z.2 s z.1) (x, t₀))
    (hq : ∀ k, Continuous (q k)) (he : ∀ k, ∃ ε, ExpansiveAt (b k) ε)
    (hb : ∀ k, Semiconj (q k) (α t₀ a) (b k)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 t₀, (∀ k x, q k (α t a x) = q k (α t₀ a x)) →
      ∃ e : X ≃ₜ X, (∀ g, Semiconj e (α t₀ g) (α t g)) ∧
        (∀ k, q k ∘ e = q k) ∧ ∀ x, dist (e x) x < δ := by
  have hc (s) (hs : s ∈ G) : Continuous (α t₀ s) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (h s hs x).comp (x := x) (f := fun y ↦ (y, t₀))
      (continuousAt_id.prodMk continuousAt_const)
  have hx := C.expansive
  rw [hF] at hx
  obtain ⟨d, hd, hsim⟩ := relative_stability_radius hG
    (fun s hs ↦ CompactSpace.uniformContinuous_of_continuous (hc s hs)) hx q
    (fun k ↦ CompactSpace.uniformContinuous_of_continuous (hq k)) b he hb
  filter_upwards [C.conjugate (lt_min hd hδ), generator_control h hd] with t ht hg hq'
  obtain ⟨e, he, hclose⟩ := ht
  have he' : Semiconj e (α t₀ a) (α t a) := by rw [← hF, ← hF]; exact he
  obtain ⟨ha, hp⟩ := hsim (α t) e.toEquiv he'
    (fun x ↦ (lt_min_iff.mp (hclose x)).1) hg hq'
  exact ⟨e, ha, hp, fun x ↦ (lt_min_iff.mp (hclose x)).2⟩

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {ρ : Γ →* Module.End ℝ L} {K : κ → Subgroup Γ} {n m : κ → ℕ}
    {B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k)}
    [∀ k, ChartedSpace (WallSpace (n k)) (Y k)]
    [∀ k, IsManifold 𝓘(ℝ, WallSpace (n k)) ∞ (Y k)]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}

/-- The positive stability conclusion of Theorem B in a family admitting
adapted charts and wall transport. The hypotheses about transport are
only required for topological conjugacies preserving all the projections. -/
theorem HyperbolicCharts.smooth_stability (C : HyperbolicCharts p A F t₀)
    (M : WallModel ρ K B)
    (hd : ∀ k, Disjoint (displacementIdeal ρ (K k)).toSubmodule (subactionFixedSpace ρ (K k)))
    (hF : ∀ t, (F t).toEquiv = α t a)
    (hG : Subgroup.closure (G : Set Γ) = ⊤)
    (h : ∀ s ∈ G, ∀ x, ContinuousAt (fun z : X × T ↦ α z.2 s z.1) (x, t₀))
    (hq : ∀ k, Continuous (q k)) (he : ∀ k, ∃ ε, ExpansiveAt (b k) ε)
    (hb : ∀ k, Semiconj (q k) (α t₀ a) (b k))
    (hw : ∀ᶠ t in 𝓝 t₀, ∀ e : X ≃ₜ X, (∀ g, Semiconj e (α t₀ g) (α t g)) →
      (∀ k, q k ∘ e = q k) →
      SpanningWalls (n := n) I I (fun k ↦ @id (Y k)) B e ∧
      SpanningWalls (n := n) I I (fun k ↦ @id (Y k)) B e.symm)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 t₀, (∀ k x, q k (α t a x) = q k (α t₀ a x)) →
      ∃ e : X ≃ₘ⟮I, I⟯ X, (∀ g, Semiconj e (α t₀ g) (α t g)) ∧
        (∀ k, q k ∘ e = q k) ∧ ∀ x, dist (e x) x < δ := by
  filter_upwards [C.relative_stability hF hG h hq he hb hδ, hw] with t hc ht hf
  obtain ⟨e, ha, hp, hd'⟩ := hc hf
  obtain ⟨h₁, h₂⟩ := ht e ha hp
  let d : X ≃ₘ⟮I, I⟯ X :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := h₁.smooth e.continuous (M.nondegenerate hd) (fun _ ↦ contMDiff_id)
      contMDiff_invFun := h₂.smooth e.symm.continuous (M.nondegenerate hd)
        (fun _ ↦ contMDiff_id) }
  exact ⟨d, ha, hp, hd'⟩

end SmoothDynamics.RankOne
