/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.MetricQuotient
public import SmoothDynamics.RankOne.AnosovExpansive

/-!
# Stability of the fibers and fixed quotient actions

The first assertion of Theorem 8.1 is a statement about equivalence
relations, even when the two bases have different smooth structures.
A conjugacy transports these relations without any regularity assumption.

For Section 6.2, a single smallness threshold works for all the prescribed
quotients, whose targets can have different dimensions. Existence of a
small conjugacy for one element is the structural stability input.
-/

@[expose] public section

open Function Filter Set Topology

namespace SmoothDynamics.RankOne

section Transport

variable {Γ X X' Y Z : Type*} [CommGroup Γ] [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Z] {α : Γ →* Equiv.Perm X}
    {β : Γ →* Equiv.Perm X'} {K : Subgroup Γ} {p : X → Y} {q : X' → Z}

/-- A marked projection is transported to a maximal factor, including
the path-connectedness of each fiber. -/
theorem IsMaximalFactor.transport (hp : IsMaximalFactor α K p) (c : X ≃ₜ X')
    (hc : ∀ t, Semiconj c (α t) (β t)) : IsMaximalFactor β K (p ∘ c.symm) := by
  have hd (t) : Semiconj c.symm (β t) (α t) :=
    (hc t).inverse_left c.left_inv c.right_inv
  refine ⟨hp.quotient.comp c.symm.isQuotientMap, ?_, ?_⟩
  · intro y
    have h := (hp.connected y).image c.continuous
    rw [c.image_eq_preimage_symm] at h
    exact h
  · intro x y
    constructor
    · intro h
      exact (hp.fibers _ _).mp (h.map c.symm.continuous fun k ↦ hd k)
    · intro h
      have h' := ((hp.fibers _ _).mpr h).map (b := fun k : K ↦ β k)
        c.continuous (fun k ↦ hc k)
      simpa using h'

/-- A conjugacy identifies the fibers even for unrelated presentations
of the two quotient spaces. -/
theorem IsMaximalFactor.same_fibers (hp : IsMaximalFactor α K p)
    (hq : IsMaximalFactor β K q) (c : X ≃ₜ X') (hc : ∀ t, Semiconj c (α t) (β t))
    (x y : X) : p x = p y ↔ q (c x) = q (c y) := by
  have ht := hp.transport c hc
  rw [← hq.fibers, ht.fibers]
  simp

end Transport


variable {X ι : Type*} [MetricSpace X] [Finite ι]
    {Y : ι → Type*} [∀ i, MetricSpace (Y i)]

/-- One radius makes all quotient projections rigid under a close
semiconjugacy. The family of base spaces can be empty. -/
theorem fixed_projection_radius (p : ∀ i, X → Y i) (hp : ∀ i, UniformContinuous (p i))
    {g : Equiv.Perm X} (B : ∀ i, Equiv.Perm (Y i))
    (he : ∀ i, ∃ ε, ExpansiveAt (B i) ε)
    (hb : ∀ i, Semiconj (p i) g (B i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : Equiv.Perm X) (c : X → X),
      Semiconj c g f → (∀ x, dist (c x) x < δ) → (∀ i, Semiconj (p i) f (B i)) →
      ∀ i, p i ∘ c = p i := by
  choose ε hε using he
  have hu : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ x y, dist x y < δ → dist (p i x) (p i y) < ε i := by
    apply eventually_all.mpr
    intro i
    obtain ⟨r, hr, hd⟩ := Metric.uniformContinuous_iff.mp (hp i) (ε i) (hε i).1
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with δ hδ x y hxy
    exact hd (hxy.trans hδ)
  obtain ⟨δ, hd, hδ⟩ := (eventually_mem_nhdsWithin.and hu).exists
  refine ⟨δ, hd, fun f c hc h hβ i ↦ ?_⟩
  exact (hε i).unique ((hβ i).comp_left hc) (hb i) (fun x ↦ hδ i (c x) x (h x))

/-- Simultaneous stability relative to a finite family of fixed factors.
Only the conjugacy of the distinguished element is an input. -/
theorem relative_stability_radius {Γ : Type*} [CommGroup Γ]
    {α : Γ →* Equiv.Perm X} {a : Γ} {S : Finset Γ} (hS : Subgroup.closure (S : Set Γ) = ⊤)
    (hα : ∀ s ∈ S, UniformContinuous (α s)) (ha : ∃ ε, ExpansiveAt (α a) ε)
    (p : ∀ i, X → Y i) (hp : ∀ i, UniformContinuous (p i))
    (B : ∀ i, Equiv.Perm (Y i)) (he : ∀ i, ∃ ε, ExpansiveAt (B i) ε)
    (hb : ∀ i, Semiconj (p i) (α a) (B i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (β : Γ →* Equiv.Perm X) (c : X ≃ X),
      Semiconj c (α a) (β a) → (∀ x, dist (c x) x < δ) →
      (∀ s ∈ S, ∀ x, dist (β s x) (α s x) < δ) →
      (∀ i, ∀ x, p i (β a x) = p i (α a x)) →
      (∀ t, Semiconj c (α t) (β t)) ∧ (∀ i, p i ∘ c = p i) := by
  obtain ⟨_, hexp⟩ := ha
  obtain ⟨r, hr, hc⟩ := exists_simultaneous_radius hS hexp hα
  obtain ⟨d, hd, hf⟩ := fixed_projection_radius p hp B he hb
  refine ⟨min r d, lt_min hr hd, fun β c h h₁ h₂ h₃ ↦ ?_⟩
  exact ⟨hc β c h (fun x ↦ (lt_min_iff.mp (h₁ x)).1) (fun s hs x ↦
    (lt_min_iff.mp (h₂ s hs x)).1), hf (β a) c h (fun x ↦ (lt_min_iff.mp (h₁ x)).2)
      (fun i x ↦ (h₃ i x).trans (hb i x))⟩

end SmoothDynamics.RankOne
