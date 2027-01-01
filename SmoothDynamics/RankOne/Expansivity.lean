/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# One expansive element controls the action

Two uniformly close semiconjugacies into an expansive system agree.
This is used both on the ambient space in Section 4 and on each of the
maximal quotient spaces in Section 6.
-/

@[expose] public section

open Function

namespace SmoothDynamics.RankOne

variable {X Y Γ : Type*}

/-- Two-sided expansivity at a given positive scale. -/
def ExpansiveAt [MetricSpace Y] (g : Equiv.Perm Y) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ y z : Y, (∀ n : ℕ, dist (g^[n] y) (g^[n] z) < ε) →
    (∀ n : ℕ, dist (g.symm^[n] y) (g.symm^[n] z) < ε) → y = z

theorem intertwines_inverse {f : Equiv.Perm X} {g : Equiv.Perm Y} {p : X → Y}
    (h : Semiconj p f g) : Semiconj p f.symm g.symm :=
  h.inverses_right f.rightInverse_symm g.leftInverse_symm

/-- Uniqueness holds even for discontinuous maps from an arbitrary
invertible system. -/
theorem ExpansiveAt.unique [MetricSpace Y] {f : Equiv.Perm X} {g : Equiv.Perm Y}
    {ε : ℝ} {p q : X → Y} (he : ExpansiveAt g ε)
    (hp : Semiconj p f g) (hq : Semiconj q f g)
    (hclose : ∀ x, dist (p x) (q x) < ε) : p = q := by
  funext x
  apply he.2
  · intro n
    rw [← hp.iterate_right n x, ← hq.iterate_right n x]
    exact hclose _
  · intro n
    rw [← (intertwines_inverse hp).iterate_right n x,
      ← (intertwines_inverse hq).iterate_right n x]
    exact hclose _

/-- For a perturbation with the same quotient dynamics, the small
conjugacy preserves the projection exactly. -/
theorem ExpansiveAt.preserves_projection [MetricSpace Y] {f f' : Equiv.Perm X}
    {g : Equiv.Perm Y} {ε : ℝ} {Q : X → Y} {c : X → X}
    (he : ExpansiveAt g ε) (hf : Semiconj Q f g) (hf' : Semiconj Q f' g)
    (hc : Semiconj c f f') (hclose : ∀ x, dist (Q (c x)) (Q x) < ε) :
    Q ∘ c = Q :=
  he.unique (hf'.comp_left hc) hf hclose

/-- A conjugacy on generators intertwines the generated subgroup. -/
theorem semiconj_on_closure [Group Γ] {α : Γ →* Equiv.Perm X}
    {β : Γ →* Equiv.Perm Y} {S : Set Γ} {c : X → Y}
    (h : ∀ s ∈ S, Semiconj c (α s) (β s))
    {a : Γ} (ha : a ∈ Subgroup.closure S) : Semiconj c (α a) (β a) := by
  induction ha using Subgroup.closure_induction with
  | mem s hs => exact h s hs
  | one =>
    rw [map_one, map_one]
    exact fun _ ↦ rfl
  | mul _ _ _ _ hs ht =>
    rw [map_mul, map_mul]
    exact hs.comp_right ht
  | inv _ _ hs =>
    rw [map_inv, map_inv]
    exact intertwines_inverse hs

theorem action_commutes [CommGroup Γ] (α : Γ →* Equiv.Perm X) (a s : Γ) :
    Semiconj (α s) (α a) (α a) := by
  intro x
  change (α s * α a) x = (α a * α s) x
  rw [← map_mul, ← map_mul, mul_comm s a]

/-- The simultaneous part of structural stability. Only a single
conjugacy, an expansivity scale and estimates on generators are used. -/
theorem simultaneous_conjugacy [CommGroup Γ] [MetricSpace X]
    {α : Γ →* Equiv.Perm X} {β : Γ →* Equiv.Perm Y}
    {a : Γ} {ε : ℝ} {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    (he : ExpansiveAt (α a) ε) (c : X ≃ Y) (hc : Semiconj c (α a) (β a))
    (hclose : ∀ s ∈ S, ∀ x, dist (c.symm (β s (c x))) (α s x) < ε) :
    ∀ t, Semiconj c (α t) (β t) := by
  have hinv : Semiconj c.symm (β a) (α a) :=
    hc.inverse_left c.leftInverse_symm c.rightInverse_symm
  have gen : ∀ s ∈ S, Semiconj c (α s) (β s) := by
    intro s hs
    have hh : Semiconj (fun x ↦ c.symm (β s (c x))) (α a) (α a) :=
      hinv.comp_left ((action_commutes β a s).comp_left hc)
    have eq := he.unique hh (action_commutes α a s) (hclose s hs)
    intro x
    rw [← congrFun eq x]
    exact c.apply_symm_apply _
  intro t
  apply semiconj_on_closure (a := t) gen
  rw [hS]
  exact Subgroup.mem_top _

private theorem common_modulus [MetricSpace X] [MetricSpace Y]
    (p : Γ → X → Y) (S : Finset Γ) (h : ∀ s ∈ S, UniformContinuous (p s))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, ∀ x y, dist x y < δ → dist (p s x) (p s y) < ε := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨ε, he, by simp⟩
  | insert s S _ ih =>
    obtain ⟨d, hd, h1⟩ := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    obtain ⟨e, he', h2⟩ := Metric.uniformContinuous_iff.mp (h s (Finset.mem_insert_self _ _)) ε he
    refine ⟨min d e, lt_min hd he', fun i hi x y hxy ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact h2 (lt_min_iff.mp hxy).2
    · exact h1 _ hit x y (lt_min_iff.mp hxy).1

/-- A single neighborhood works simultaneously for all elements.
The inputs are uniform proximity of the perturbed generators to the old
ones and of the one-element conjugacy to the identity. -/
theorem exists_simultaneous_radius [CommGroup Γ] [MetricSpace X]
    {α : Γ →* Equiv.Perm X} {a : Γ} {ε : ℝ} {S : Finset Γ}
    (hS : Subgroup.closure (S : Set Γ) = ⊤) (he : ExpansiveAt (α a) ε)
    (hα : ∀ s ∈ S, UniformContinuous (α s)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (β : Γ →* Equiv.Perm X) (c : X ≃ X),
      Semiconj c (α a) (β a) → (∀ x, dist (c x) x < δ) →
      (∀ s ∈ S, ∀ x, dist (β s x) (α s x) < δ) →
      ∀ t, Semiconj c (α t) (β t) := by
  have hε : 0 < ε / 3 := div_pos he.1 (by norm_num)
  obtain ⟨d, hd, hm⟩ := common_modulus (fun s ↦ ⇑(α s)) S hα hε
  refine ⟨min d (ε / 3), lt_min hd hε, ?_⟩
  intro β c hc h₁ h₂
  refine simultaneous_conjugacy (S := (S : Set Γ)) hS he c hc ?_
  intro s hs x
  have hx := hm s hs (c x) x (lt_min_iff.mp (h₁ x)).1
  have hy := (lt_min_iff.mp (h₂ s hs (c x))).2
  have hz := (lt_min_iff.mp (h₁ (c.symm (β s (c x))))).2
  rw [c.apply_symm_apply, dist_comm] at hz
  refine (dist_triangle (c.symm (β s (c x))) (β s (c x)) (α s x)).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add le_rfl (dist_triangle (β s (c x)) (α s (c x)) (α s x))) ?_
  linarith only [hx, hy, hz]

end SmoothDynamics.RankOne
