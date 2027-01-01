/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.SeparatedMap
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Countable

/-!
# Counting source covers and lifts

A finite-index subgroup of a finitely generated group is determined by a
finite permutation action and one point of the permutation set. A lift
over a connected space is determined by the image of one point. These
are the two counting facts needed for fixed-source virtual comparisons.
-/

@[expose] public section

open Function

namespace SmoothDynamics.RankOne

/-- There are at most countably many finite-index subgroups, including
those that are not normal. -/
theorem countable_finiteIndex (Γ : Type*) [Group Γ] [Group.FG Γ] :
    Set.Countable {K : Subgroup Γ | K.FiniteIndex} := by
  classical
  obtain ⟨s, hs⟩ := Group.exists_of_isMulFG Γ
  let _ (n : ℕ) : Countable (Γ →* Equiv.Perm (Fin n)) := by
    let r : (Γ →* Equiv.Perm (Fin n)) → (s → Equiv.Perm (Fin n)) := fun ρ i => ρ i
    have hr : Injective r := fun {_ _} h => MonoidHom.eq_of_eqOn_dense hs
      (fun x hx => congrFun h ⟨x, hx⟩)
    exact hr.countable
  let U := {K : Subgroup Γ | K.FiniteIndex}
  let code (K : U) : Σ n : ℕ, (Γ →* Equiv.Perm (Fin n)) × Fin n :=
    let _ : K.val.FiniteIndex := K.property
    let e := Finite.equivFin (Γ ⧸ K.val)
    ⟨_, e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Γ (Γ ⧸ K.val)), e (1 : Γ)⟩
  have hmem (K : U) (a : Γ) : a ∈ K.val ↔ ((code K).2.1 a) (code K).2.2 = (code K).2.2 := by
    let _ : K.val.FiniteIndex := K.property
    let e := Finite.equivFin (Γ ⧸ K.val)
    change a ∈ K.val ↔ e.permCongr (MulAction.toPerm a) (e (1 : Γ)) = e (1 : Γ)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, e.injective.eq_iff]
    change a ∈ K.val ↔ ((↑(a * 1) : Γ ⧸ K.val) = ↑(1 : Γ))
    rw [mul_one, eq_comm (a := (↑a : Γ ⧸ K.val)), QuotientGroup.eq, inv_one, one_mul]
  have hinj : Injective code := by
    intro K J h
    apply Subtype.ext
    ext a
    rw [hmem K, hmem J, h]
  exact Set.countable_coe_iff.mp hinj.countable

/-- Finite fibers give finitely many continuous lifts of a fixed
dynamical map. The lift itself is allowed to permute the sheets. -/
theorem finite_lifts {X Y : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    {p : X → Y} (hp : IsLocallyInjective p) (hf : ∀ y, (p ⁻¹' {y}).Finite) (g : Y → Y) :
    Set.Finite {f : Equiv.Perm X | Continuous f ∧ Semiconj p f g} := by
  let x : X := Classical.arbitrary X
  let U := {f : Equiv.Perm X | Continuous f ∧ Semiconj p f g}
  let code : U → p ⁻¹' {g (p x)} := fun f => ⟨f.val x, f.property.2 x⟩
  have hinj : Injective code := by
    intro f f' h
    apply Subtype.ext
    apply Equiv.ext
    apply congrFun
    exact (T2Space.isSeparatedMap p).eq_of_comp_eq hp f.property.1 f'.property.1
      (funext fun y => (f.property.2 y).trans (f'.property.2 y).symm) x
      (congrArg Subtype.val h)
  let _ := (hf (g (p x))).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective code hinj)

end SmoothDynamics.RankOne
